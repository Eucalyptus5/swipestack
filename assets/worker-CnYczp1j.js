function e(e,t){for(let t of[`/arena`,`/arena/py`,`/arena/py/kit`])try{e.FS.mkdir(t)}catch{}for(let[n,r]of Object.entries(t))e.FS.writeFile(n,r);return e.runPython(`import sys
if '/arena/py' not in sys.path: sys.path.insert(0, '/arena/py')`),e.pyimport(`arena_harness`)}function t(t,n,r){let i,a,o;return async s=>{if(s.type===`load`)try{i=await t(s.base),a=e(i,n),a.calibrate(),r({type:`ready`,calibrationMs:a.calibrate()})}catch(e){r({type:`failed`,message:String(e?.message??e)})}else try{if(s.type===`prepare`){let e=JSON.parse(a.prepare(s.code,s.meta,s.tests,s.slug,s.checker??null));r({type:`prepared`,id:s.id,...e})}else s.type===`exercise`?(o??=i.pyimport(`exercise`),r({type:`exercised`,id:s.id,run:o.run(s.job)})):r({type:`row`,id:s.id,row:a.run_case(s.index)})}catch(e){r({type:`fatal`,id:s.id,message:String(e?.message??e)})}}}const n=t(async e=>{let t=`${e}pyodide/`,{loadPyodide:n}=await import(
/* @vite-ignore */
`${t}pyodide.mjs`);return n({indexURL:t,stdout:()=>{},stderr:()=>{}})},{"/arena/py/arena_harness.py":`"""kit/harness.py (offline-practice 1eb15d7) for Python inside a web page (Pyodide).

The page calls prepare() once per run and run_case() once per test, so it can time each case and
stop a case that never ends by ending the worker: there are no signals here. Results keep the
kit's shape and wording. One addition: freeing a long chain of nodes recurses in C, and in a
browser that overflows the stack and kills Python (a 10,000-node list does it). So every structure
a case touches stays alive until the case ends, and is then taken apart one node at a time.
"""

from __future__ import annotations

import copy
import gc
import importlib.util
import io
import json
import re
import sys
import time
import traceback
from pathlib import Path

from kit import checkers, codecs

PRINT_LIMIT = 2000
RECURSION_LIMIT = 12000
MAX_FRAMES = 10
COPY_TYPES = frozenset({"RandomList", "Graph"})
NODE_TYPES = frozenset(codecs.TYPES - codecs.PLAIN)
NEW_NODES = "the copy must be new nodes, but the answer reuses nodes from the input"
NOT_IN_PLACE = "input was not changed in place; the return value is ignored"
SHAPES = {
    "TreeNodeVal": "TreeNode",
    "RandomList": "Node",
    "Graph": "Node",
    "list[ListNode]": "list of ListNode",
}
BLANK_NUMBER = re.compile(r"#\\s*blank\\s+(\\d+)")
WORK = Path("/arena/work")
CODE = WORK / "solution.py"
# The modules whose objects are taken apart after each case.
OWNERS = frozenset({"solution", "kit.structures"})


class Capture(io.TextIOBase):
    def __init__(self):
        self.parts = []
        self.size = 0

    def writable(self):
        return True

    def write(self, s):
        if self.size < PRINT_LIMIT:
            self.parts.append(s[: PRINT_LIMIT - self.size])
        self.size += len(s)
        return len(s)

    def text(self) -> str:
        out = "".join(self.parts)
        if self.size > PRINT_LIMIT:
            out += "\\n... (%d chars printed in all)" % self.size
        return out


class Job:
    def __init__(self, pdir: Path, meta: dict, cases: list):
        self.pdir = pdir
        self.code = CODE
        self.meta = meta
        self.cases = cases
        self.cls = None
        self.keep = []  # every structure of the case under way, until it is taken apart
        self.nodes = meta["kind"] == "design" or any(t in NODE_TYPES for t in _types(meta))


JOB = None


def _types(meta) -> list:
    sigs = meta.get("methods") or [{"params": meta.get("params", []), "returns": meta.get("returns")}]
    out = []
    for s in sigs:
        out += [p["type"] for p in s["params"]]
        if s.get("returns"):
            out.append(s["returns"]["type"])
    return out


class _captured:
    def __enter__(self):
        self.cap = Capture()
        self.saved = sys.stdout, sys.stderr
        sys.stdout = sys.stderr = self.cap
        return self.cap

    def __exit__(self, *exc):
        sys.stdout, sys.stderr = self.saved
        return False


def _timed(fn):
    """(value, exception, seconds). The page enforces the time limit from outside."""
    start = time.perf_counter()
    try:
        return fn(), None, time.perf_counter() - start
    except BaseException as exc:
        return None, exc, time.perf_counter() - start


def _failure(exc, job):
    """(status, error) for an exception raised while running learner code."""
    frames = [f for f in traceback.extract_tb(exc.__traceback__) if f.filename == str(job.code)]
    if isinstance(exc, NotImplementedError) and str(exc) == "starter":
        name = frames[-1].name if frames else "the method"
        return "starter", "%s is still the starter: write %s, then run it again" % (job.code.name, name)
    if isinstance(exc, NameError) and "'___'" in str(exc) and frames:
        frame = frames[-1]
        number = BLANK_NUMBER.search(frame.line or "")
        where = "line %d" % frame.lineno
        if number:
            where = "blank %s on %s" % (number.group(1), where)
        return "blank", "%s is still ___: fill it in, then run it again" % where
    shown = [
        traceback.FrameSummary(job.code.name, f.lineno, f.name, line=f.line)
        for f in frames[-MAX_FRAMES:]
    ]
    text = "Traceback (most recent call last):\\n" + "".join(traceback.format_list(shown))
    text += "".join(traceback.format_exception_only(type(exc), exc))
    return "crash", text.rstrip("\\n")


def _syntax(exc, job) -> str:
    lines = ["SyntaxError in %s on line %d: %s" % (job.code.name, exc.lineno or 0, exc.msg)]
    if exc.text:
        text = exc.text.rstrip("\\n")
        stripped = text.lstrip()
        lines.append("    " + stripped.rstrip())
        if exc.offset:
            lines.append("    " + " " * max(exc.offset - 1 - (len(text) - len(stripped)), 0) + "^")
    return "\\n".join(lines)


def _load(job):
    spec = importlib.util.spec_from_file_location("solution", str(job.code))
    module = importlib.util.module_from_spec(spec)
    sys.modules["solution"] = module
    spec.loader.exec_module(module)
    return module


def _method_names(meta) -> list:
    if meta["kind"] in ("design", "roundtrip"):
        return [m["name"] for m in meta["methods"]]
    return [meta["method"]]


def _start(job):
    """The learner's class, or (kind, message) when the file cannot be used."""
    with _captured():
        module, exc, _ = _timed(lambda: _load(job))
    if isinstance(exc, SyntaxError):
        return ("syntax", _syntax(exc, job))
    if exc is not None:
        status, error = _failure(exc, job)
        if status == "crash":
            error = "%s failed while loading:\\n%s" % (job.code.name, error)
        return (status, error)
    name = job.meta["class"]
    cls = getattr(module, name, None)
    if not isinstance(cls, type):
        return ("crash", "%s defines no class %s" % (job.code.name, name))
    for method in _method_names(job.meta):
        if not callable(getattr(cls, method, None)):
            return ("crash", "class %s has no method %s" % (name, method))
    return cls


def _dumps(value) -> str:
    return json.dumps(value, default=repr)


def _shown(names, values) -> str:
    return "\\n".join("%s = %s" % (n, _dumps(v)) for n, v in zip(names, values))


def _decode_one(job, type_name, value, ctx):
    obj = codecs.decode(type_name, value, ctx)
    job.keep.append(obj)
    return obj


def _decode(job, params, args) -> list:
    ctx, out = {}, []
    for p, a in zip(params, args):
        obj = _decode_one(job, p["type"], copy.deepcopy(a), ctx)
        ctx.setdefault(p["type"], obj)
        out.append(obj)
    return out


def _input_ids(params, decoded) -> set:
    return {
        id(n)
        for p, obj in zip(params, decoded)
        if p["type"] in COPY_TYPES
        for n in codecs.nodes(p["type"], obj)
    }


def _answer(job, type_name, raw, inputs):
    """(encoded answer, error) for a value the learner returned."""
    job.keep.append(raw)
    try:
        if inputs and any(id(n) in inputs for n in codecs.nodes(type_name, raw)):
            try:
                raw = codecs.encode(type_name, raw)
            except codecs.CodecError:
                pass
            return raw, NEW_NODES
        return codecs.encode(type_name, raw), None
    except codecs.CodecError as exc:
        return None, str(exc)
    except (AttributeError, TypeError):
        shape = SHAPES.get(type_name, type_name)
        return raw, "the answer must be a %s, not %s" % (shape, type(raw).__name__)


def _row(status, shown, expected, got=None, error=None, seconds=0.0) -> dict:
    return {
        "status": status,
        "shown_input": shown,
        "expected": expected,
        "got": got,
        "error": error,
        "seconds": seconds,
    }


def _make(job, *args):
    obj = job.cls(*args)
    job.keep.append(obj)
    return obj


def _function(job, case, args) -> dict:
    meta = job.meta
    params, rtype = meta["params"], meta["returns"]["type"]
    shown = _shown([p["name"] for p in params], args)
    decoded = _decode(job, params, args)
    inputs = _input_ids(params, decoded) if rtype in COPY_TYPES else set()
    raw, exc, seconds = _timed(lambda: getattr(_make(job), meta["method"])(*decoded))
    if exc is not None:
        status, error = _failure(exc, job)
        return _row(status, shown, case["expected"], None, error, seconds)
    got, error = _answer(job, rtype, raw, inputs)
    if error is None:
        error = checkers.compare(meta["checker"], case["expected"], got, args, job.pdir)
    return _row("pass" if error is None else "wrong", shown, case["expected"], got, error, seconds)


def _inplace(job, case, args) -> dict:
    meta = job.meta
    params, k = meta["params"], meta["inplace_arg"]
    kind = params[k]["type"]
    shown = _shown([p["name"] for p in params], args)
    decoded = _decode(job, params, args)
    before = codecs.encode(kind, _decode_one(job, kind, copy.deepcopy(args[k]), {}))
    _, exc, seconds = _timed(lambda: getattr(_make(job), meta["method"])(*decoded))
    if exc is not None:
        status, error = _failure(exc, job)
        return _row(status, shown, case["expected"], None, error, seconds)
    got, error = _answer(job, kind, decoded[k], set())
    if error is None:
        error = checkers.compare(meta["checker"], case["expected"], got, args, job.pdir)
        if error is not None and got == before:
            error = NOT_IN_PLACE
    return _row("pass" if error is None else "wrong", shown, case["expected"], got, error, seconds)


def _call(op, args) -> str:
    return "%s(%s)" % (op, ", ".join(_dumps(a) for a in args))


def _design(job, case, args) -> dict:
    meta = job.meta
    specs = {m["name"]: m for m in meta["methods"]}
    ops, expected = case["ops"], case["expected"]
    shown = _shown(["ops", "args"], [ops, args])
    outputs, at = [], [0]

    def replay():
        obj = None
        for i, (op, op_args) in enumerate(zip(ops, args)):
            at[0] = i
            spec = specs["__init__" if i == 0 else op]
            decoded = _decode(job, spec["params"], op_args)
            out = error = None
            if i == 0:
                obj = _make(job, *decoded)
            else:
                raw = getattr(obj, op)(*decoded)
                if spec["returns"] is not None:
                    out, error = _answer(job, spec["returns"]["type"], raw, set())
            outputs.append(out)
            if error or checkers.compare(meta["checker"], expected[i], out, op_args, job.pdir):
                return i, error
        return None

    found, exc, seconds = _timed(replay)
    i = at[0]
    if exc is not None:
        status, error = _failure(exc, job)
        if status == "crash":
            error = "op %d: %s raised an error\\n%s" % (i, _call(ops[i], args[i]), error)
        return _row(status, shown, expected, outputs, error, seconds)
    if found is None:
        return _row("pass", shown, expected, outputs, None, seconds)
    i, error = found
    if error:
        lines = ["op %d: %s: %s" % (i, _call(ops[i], args[i]), error)]
    else:
        lines = [
            "op %d: %s returned %s, expected %s"
            % (i, _call(ops[i], args[i]), _dumps(outputs[i]), _dumps(expected[i]))
        ]
    first = max(0, i - 5)
    if i:
        lines.append("the %s before it:" % ("op" if i == 1 else "%d ops" % (i - first)))
    for j in range(first, i):
        entry = "  op %d  %s" % (j, _call(ops[j], args[j]))
        if outputs[j] is not None:
            entry += " -> " + _dumps(outputs[j])
        lines.append(entry)
    return _row("wrong", shown, expected, outputs, "\\n".join(lines), seconds)


def _roundtrip(job, case, args) -> dict:
    meta = job.meta
    enc, dec = meta["methods"]
    kind = enc["params"][0]["type"]
    x = args[0]
    shown = _shown([enc["params"][0]["name"]], [x])
    expected = codecs.encode(kind, _decode_one(job, kind, copy.deepcopy(x), {}))

    def both():
        text = getattr(_make(job), enc["name"])(_decode_one(job, kind, copy.deepcopy(x), {}))
        if not isinstance(text, str):
            return False, text
        return True, getattr(_make(job), dec["name"])(text)

    value, exc, seconds = _timed(both)
    if exc is not None:
        status, error = _failure(exc, job)
        return _row(status, shown, expected, None, error, seconds)
    encoded, raw = value
    if not encoded:
        error = "encode must return a str, not %s" % type(raw).__name__
        return _row("wrong", shown, expected, raw, error, seconds)
    got, error = _answer(job, kind, raw, set())
    if error is None:
        error = checkers.compare(meta["checker"], expected, got, args, job.pdir)
    return _row("pass" if error is None else "wrong", shown, expected, got, error, seconds)


HANDLERS = {"function": _function, "inplace": _inplace, "design": _design, "roundtrip": _roundtrip}


def _take_apart(job) -> None:
    """Empties every object of the learner's and the kit's node classes while all of them are
    still held, by the list below and by job.keep, so that freeing them later never recurses."""
    if job.nodes:
        for obj in gc.get_objects():
            if type(obj).__module__ in OWNERS and not isinstance(obj, type):
                attrs = getattr(obj, "__dict__", None)
                if attrs is not None:
                    attrs.clear()
    job.keep.clear()


def prepare(code: str, meta_json: str, tests_json: str, slug: str, checker_source) -> str:
    """Loads the learner's code. Returns {"total": n}, or {"kind", "message"} when it cannot run."""
    global JOB
    sys.setrecursionlimit(RECURSION_LIMIT)
    pdir = Path("/arena/problems") / slug
    pdir.mkdir(parents=True, exist_ok=True)
    if checker_source:
        (pdir / "checker.py").write_text(checker_source, encoding="utf-8")
    WORK.mkdir(parents=True, exist_ok=True)
    CODE.write_text(code, encoding="utf-8")
    sys.modules.pop("solution", None)
    importlib.invalidate_caches()
    JOB = Job(pdir, json.loads(meta_json), json.loads(tests_json)["cases"])
    started = _start(JOB)
    if not isinstance(started, type):
        kind, message = started
        return json.dumps({"kind": kind, "message": message})
    JOB.cls = started
    return json.dumps({"total": len(JOB.cases)})


def run_case(index: int) -> str:
    """One case as the kit's row, with "status" still in it: pass, wrong, crash, starter or blank."""
    job = JOB
    case = job.cases[index]
    try:
        with _captured() as cap:
            row = HANDLERS[job.meta["kind"]](job, case, codecs.expand(case["args"]))
        row.update(name=case["name"], covers=case["covers"], stdout=cap.text())
        row["passed"] = row["status"] == "pass"
        return json.dumps(row, default=repr)
    finally:
        _take_apart(job)


def calibrate() -> float:
    """Milliseconds for a fixed piece of work, to scale time limits to this device."""
    start = time.perf_counter()
    total = 0
    for i in range(300000):
        total += i * i % 7
    return (time.perf_counter() - start) * 1000
`,"/arena/py/exercise.py":`"""The short written exercises that end a lesson: the learner's Python against lines that must be
true, or their query against small sets of tables. The page sends one job and waits for one answer,
and ends the worker when none comes. The answer has the shape of \`Run\` in src/practice/runner.ts.
"""

from __future__ import annotations

import ast
import json
import sqlite3
import sys
import traceback
from collections import Counter

from arena_harness import _captured
from kit import codecs, structures

CODE = "your code"  # the name under which the page looks for the learner's lines
DEPTH = 1000  # Python's own limit. The Arena's is higher
LONG = 160

# For the tests: lists and trees from plain values, and back.
HELPERS = {
    "ListNode": structures.ListNode,
    "TreeNode": structures.TreeNode,
    "linked": lambda values: codecs.decode("ListNode", values, {}),
    "values": lambda head: codecs.encode("ListNode", head),
    "tree": lambda values: codecs.decode("TreeNode", values, {}),
}


def _short(text: str) -> str:
    return text if len(text) <= LONG else text[:LONG] + "…"


def _line(exc):
    """The learner's line that an error came from, the innermost one."""
    lines = [f.lineno for f in traceback.extract_tb(exc.__traceback__) if f.filename == CODE]
    return lines[-1] if lines else None


def _stopped(line, message: str) -> dict:
    where = "%s:%d: error: " % (CODE, line) if line else ""
    return {"status": "compile-error", "tests": [], "messages": where + message, "errorLines": [line] if line else []}


def _check(text: str, names: dict):
    """(passed, what the learner's side of the comparison gave)"""
    tree = ast.parse(text, "tests", "eval")
    names = dict(names)
    if not isinstance(tree.body, ast.Compare):
        got = eval(compile(tree, "tests", "eval"), names)
        return bool(got), got
    got = names["_got"] = eval(compile(ast.Expression(tree.body.left), "tests", "eval"), names)
    shown = repr(got)  # before the rest runs
    tree.body.left = ast.copy_location(ast.Name("_got", ast.Load()), tree.body.left)
    return bool(eval(compile(tree, "tests", "eval"), names)), shown if got is not None else None


def _python(job: dict) -> dict:
    names = {"__name__": "solution", **HELPERS}
    try:
        exec(compile(job["code"], CODE, "exec"), names)
    except SyntaxError as exc:
        return _stopped(exc.lineno if exc.filename == CODE else None, exc.msg)
    except Exception as exc:
        return _stopped(_line(exc), "%s: %s" % (type(exc).__name__, exc))
    tests = []
    for text in filter(None, map(str.strip, job["tests"].split("\\n"))):
        try:
            ok, got = _check(text, names)
            detail = "" if ok else "got None: is a return missing?" if got is None else "got %s" % _short(str(got))
        except Exception as exc:
            line = _line(exc)
            ok, detail = False, "%s%s: %s" % (type(exc).__name__, " on line %d" % line if line else "", _short(str(exc)))
        tests.append({"name": text, "pass": ok, "detail": detail})
    return {"status": "ran", "tests": tests}


def _rows(script: str, query: str):
    """The rows, or None when the statement gives none."""
    db = sqlite3.connect(":memory:")
    try:
        db.executescript(script)
        cursor = db.execute(query)
        if cursor.description is None:
            return None
        return [tuple(round(v, 9) if isinstance(v, float) else v for v in row) for row in cursor]
    finally:
        db.close()


def _row(row: tuple) -> str:
    return _short("(%s)" % ", ".join("NULL" if v is None else repr(v) for v in row))


def _difference(got: list, want: list, ordered: bool) -> str:
    missing, extra = Counter(want) - Counter(got), Counter(got) - Counter(want)
    if not missing and not extra:
        return "the rows are right, but not their order" if ordered and got != want else ""
    said = ["%s is missing" % _row(next(iter(missing)))] if missing else []
    if extra:
        said.append("%s should not be there" % _row(next(iter(extra))))
    return "%d rows, and %d are right: %s" % (len(got), len(want), ", and ".join(said))


def _sql(job: dict) -> dict:
    tests = []
    for i, script in enumerate(job["tables"]):
        try:
            got = _rows(script, job["code"])
        except sqlite3.ProgrammingError as exc:
            if "one statement" not in str(exc):
                return _stopped(None, str(exc))
            return _stopped(None, "This takes one statement, with nothing after its semicolon.")
        except (sqlite3.Error, sqlite3.Warning) as exc:
            return _stopped(None, str(exc))
        if got is None:
            empty = not any(l.split("--")[0].strip(" ;") for l in job["code"].split("\\n"))
            return _stopped(None, "There is no query yet." if empty else "This gives no rows back. Write a select.")
        why = _difference(got, _rows(script, job["reference"]), job["ordered"])
        tests.append({"name": "The tables you see" if i == 0 else "Hidden tables %d" % i, "pass": not why, "detail": why})
    return {"status": "ran", "tests": tests}


def run(text: str) -> str:
    job, depth = json.loads(text), sys.getrecursionlimit()
    sys.setrecursionlimit(DEPTH)
    try:
        with _captured() as printed:
            answer = _sql(job) if job["in"] == "sql" else _python(job)
    finally:
        sys.setrecursionlimit(depth)
    if answer["status"] == "ran":
        answer["messages"] = printed.text().rstrip("\\n")
    return json.dumps(answer)
`,"/arena/py/kit/__init__.py":``,"/arena/py/kit/checkers.py":`from __future__ import annotations

import importlib.util
import json
from pathlib import Path

TOLERANCE = 1e-5
_custom = {}


def _show(value) -> str:
    return json.dumps(value, default=repr)


def _key(value) -> str:
    return json.dumps(value, sort_keys=True, default=repr)


def _items(n: int) -> str:
    return "%d item%s" % (n, "" if n == 1 else "s")


def _difference(expected, got, path="") -> str:
    if isinstance(expected, list) and isinstance(got, list):
        for i, (e, g) in enumerate(zip(expected, got)):
            if e != g:
                return _difference(e, g, "%s[%d]" % (path, i))
        return "%s has %s; expected %d" % (path or "the answer", _items(len(got)), len(expected))
    if path:
        return "first difference at %s: expected %s, got %s" % (path, _show(expected), _show(got))
    return "the answer differs from the expected value"


def _close(expected, got) -> bool:
    if isinstance(expected, list) and isinstance(got, list):
        return len(expected) == len(got) and all(_close(e, g) for e, g in zip(expected, got))
    numbers = (int, float)
    if (
        isinstance(expected, numbers)
        and isinstance(got, numbers)
        and not isinstance(expected, bool)
        and not isinstance(got, bool)
    ):
        gap = abs(expected - got)
        return gap <= TOLERANCE or gap <= TOLERANCE * abs(expected)
    return expected == got


def _check_module(pdir: Path):
    path = Path(pdir) / "checker.py"
    if path not in _custom:
        spec = importlib.util.spec_from_file_location("checker_%d" % len(_custom), str(path))
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        _custom[path] = module
    return _custom[path]


def compare(checker: str, expected, got, args: list, pdir: Path) -> "str | None":
    """None means a pass; otherwise the reason the learner sees."""
    if checker == "exact":
        return None if got == expected else _difference(expected, got)
    if checker in ("unordered", "unordered_deep"):
        if not isinstance(got, list):
            return "the answer must be a list"
        if checker == "unordered_deep":
            expected = [sorted(x, key=_key) if isinstance(x, list) else x for x in expected]
            got = [sorted(x, key=_key) if isinstance(x, list) else x for x in got]
            how = "ignoring order both inside and between the inner lists"
        else:
            how = "ignoring the order of the list"
        if sorted(expected, key=_key) == sorted(got, key=_key):
            return None
        if len(got) != len(expected):
            return "the answer has %s; expected %d" % (_items(len(got)), len(expected))
        return "the items differ from the expected ones, even %s" % how
    if checker == "float":
        if _close(expected, got):
            return None
        return "the answer is not within 1e-5 of the expected value"
    if checker == "custom":
        return _check_module(pdir).check(args, expected, got)
    raise ValueError("unknown checker %r" % checker)
`,"/arena/py/kit/codecs.py":`from __future__ import annotations

import copy
import random
from collections import deque

from kit.structures import GraphNode, ListNode, RandomNode, TreeNode

PLAIN = frozenset({"int", "float", "str", "bool", "list"})
TYPES = PLAIN | {
    "ListNode",
    "list[ListNode]",
    "CycleList",
    "TreeNode",
    "TreeNodeRef",
    "TreeNodeVal",
    "RandomList",
    "Graph",
}


class CodecError(ValueError):
    """A returned structure that cannot be encoded; the message is shown to the learner."""


def expand(value):
    if isinstance(value, list):
        return [expand(v) for v in value]
    if not isinstance(value, dict):
        return value
    if len(value) == 1:
        key, spec = next(iter(value.items()))
        if key == "$range":
            return list(range(*spec))
        if key == "$repeat":
            item = expand(spec[0])
            if isinstance(item, (list, dict)):
                return [copy.deepcopy(item) for _ in range(spec[1])]
            return [item] * spec[1]
        if key == "$shuffle":
            items = expand(spec[0])
            random.Random(spec[1]).shuffle(items)
            return items
        if key == "$concat":
            return [x for part in spec for x in expand(part)]
    return {k: expand(v) for k, v in value.items()}


def _linked(values):
    head = None
    for v in reversed(values):
        head = ListNode(v, head)
    return head


def _tree(values):
    if not values or values[0] is None:
        return None
    root = TreeNode(values[0])
    queue = deque([root])
    i = 1
    while queue and i < len(values):
        node = queue.popleft()
        if values[i] is not None:
            node.left = TreeNode(values[i])
            queue.append(node.left)
        i += 1
        if i < len(values) and values[i] is not None:
            node.right = TreeNode(values[i])
            queue.append(node.right)
        i += 1
    return root


def _find(root, val):
    queue = deque([root])
    while queue:
        node = queue.popleft()
        if node is None:
            continue
        if node.val == val:
            return node
        queue.extend((node.left, node.right))
    raise ValueError("no node holds %r in the tree" % (val,))


def decode(type_name: str, value, ctx: dict) -> object:
    """ctx maps a type name to the first decoded argument of that type."""
    if type_name in PLAIN:
        return value
    if type_name == "ListNode":
        return _linked(value)
    if type_name == "list[ListNode]":
        return [_linked(v) for v in value]
    if type_name == "CycleList":
        nodes = [ListNode(v) for v in value["values"]]
        for a, b in zip(nodes, nodes[1:]):
            a.next = b
        if nodes and value["pos"] >= 0:
            nodes[-1].next = nodes[value["pos"]]
        return nodes[0] if nodes else None
    if type_name == "TreeNode":
        return _tree(value)
    if type_name == "TreeNodeRef":
        return None if value is None else _find(ctx["TreeNode"], value)
    if type_name == "RandomList":
        nodes = [RandomNode(v) for v, _ in value]
        for a, b in zip(nodes, nodes[1:]):
            a.next = b
        for node, (_, r) in zip(nodes, value):
            node.random = None if r is None else nodes[r]
        return nodes[0] if nodes else None
    if type_name == "Graph":
        nodes = [GraphNode(i + 1) for i in range(len(value))]
        for node, adjacent in zip(nodes, value):
            node.neighbors = [nodes[j - 1] for j in adjacent]
        return nodes[0] if nodes else None
    raise ValueError("unknown parameter type %r" % type_name)


def _plain(obj):
    if isinstance(obj, (list, tuple)):
        return [_plain(x) for x in obj]
    return obj


def _chain(head):
    nodes, seen = [], set()
    while head is not None:
        if id(head) in seen:
            raise CodecError(
                "the returned list has a cycle: after %d nodes it comes back to the node holding %r"
                % (len(nodes), head.val)
            )
        seen.add(id(head))
        nodes.append(head)
        head = head.next
    return nodes


def _tree_values(root):
    out, seen = [], set()
    queue = deque([root])
    while queue:
        node = queue.popleft()
        if node is None:
            out.append(None)
            continue
        if id(node) in seen:
            raise CodecError("the returned tree reaches the node holding %r twice" % (node.val,))
        seen.add(id(node))
        out.append(node.val)
        queue.extend((node.left, node.right))
    while out and out[-1] is None:
        out.pop()
    return out


def _graph_nodes(start):
    if start is None:
        return []
    seen = {id(start): start}
    queue = deque([start])
    while queue:
        for m in queue.popleft().neighbors:
            if id(m) not in seen:
                seen[id(m)] = m
                queue.append(m)
    return list(seen.values())


def nodes(type_name: str, obj) -> list:
    """Every node reachable from obj, for the check that a copy shares none with its input."""
    if type_name == "RandomList":
        chain = _chain(obj)
        return chain + [n.random for n in chain if n.random is not None]
    if type_name == "Graph":
        return _graph_nodes(obj)
    return []


def encode(type_name: str, obj) -> object:
    if type_name in PLAIN:
        return _plain(obj)
    if type_name == "ListNode":
        return [n.val for n in _chain(obj)]
    if type_name == "list[ListNode]":
        return [[n.val for n in _chain(head)] for head in obj]
    if type_name == "TreeNode":
        return _tree_values(obj)
    if type_name == "TreeNodeVal":
        return None if obj is None else obj.val
    if type_name == "RandomList":
        chain = _chain(obj)
        index = {id(n): i for i, n in enumerate(chain)}
        out = []
        for i, n in enumerate(chain):
            if n.random is not None and id(n.random) not in index:
                raise CodecError("the random pointer of node %d leaves the returned list" % i)
            out.append([n.val, None if n.random is None else index[id(n.random)]])
        return out
    if type_name == "Graph":
        return [
            [m.val for m in n.neighbors] for n in sorted(_graph_nodes(obj), key=lambda n: n.val)
        ]
    raise ValueError("unknown return type %r" % type_name)
`,"/arena/py/kit/structures.py":`from __future__ import annotations


class ListNode:
    def __init__(self, val=0, next=None):
        self.val = val
        self.next = next

    def __repr__(self):
        return "ListNode(%r)" % (self.val,)


class TreeNode:
    def __init__(self, val=0, left=None, right=None):
        self.val = val
        self.left = left
        self.right = right

    def __repr__(self):
        return "TreeNode(%r)" % (self.val,)


class RandomNode:
    def __init__(self, x, next=None, random=None):
        self.val = x
        self.next = next
        self.random = random

    def __repr__(self):
        return "Node(%r)" % (self.val,)


class GraphNode:
    def __init__(self, val=0, neighbors=None):
        self.val = val
        self.neighbors = neighbors if neighbors is not None else []

    def __repr__(self):
        return "Node(%r)" % (self.val,)
`},e=>postMessage(e));onmessage=({data:e})=>void n(e);