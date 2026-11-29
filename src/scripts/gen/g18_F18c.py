"""Проверка трудных задач раздела 18, добавленных исправителем F18c (занятия 93–102).

Карточки написаны вручную в src/data/zadachi/18.md; здесь проверяется вычислимая часть каждой:
строки выводов (через lf_engine.check), составы классов, модели, полные переборы для «нельзя».
Запуск: python3 src/scripts/gen/g18_F18c.py  (печатает OK или падает на assert).
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from lf_engine import check, closure  # noqa: E402

B = (False, True)


def taut(f, n):
    return all(f(*v) for v in itertools.product(B, repeat=n))


def imp(a, b):
    return (not a) or b


# ---------------------------------------------------------------- 18.04-004: кванторы для индивидных переменных
def r1(p):  # (t -> I) ∧ X ⊢ (∀t)X
    a, x = p
    return ("A", a[1], x) if a[0] == "I" else None


def r2(p):  # (t -> I) ∧ (∃t)X ⊢ X
    a, x = p
    return x[2] if a[0] == "I" and isinstance(x, tuple) and x[0] == "E" and x[1] == a[1] else None


def c_18_04_004():
    P = "P(a,b,c)"
    prem = [("I", "a"), ("I", "b"), ("I", "c"), ("E", "a", ("E", "b", ("E", "c", P)))]
    lines = [(f, "посылка", ()) for f in prem] + [
        (("E", "b", ("E", "c", P)), "2", (1, 4)),
        (("E", "c", P), "2", (2, 5)),
        (P, "2", (3, 6)),
        (("A", "b", P), "1", (2, 7)),
        (("A", "a", ("A", "b", P)), "1", (1, 8)),
        (("A", "c", ("A", "a", ("A", "b", P))), "1", (3, 9)),
    ]
    rules = [("1", 2, r1), ("2", 2, r2)]
    assert check(lines, rules, prem) == [], "18.04-004"
    # для n = 1..4 и любой перестановки ∀-префикс выводим из ∃-префикса
    for n in range(1, 5):
        vs = "abcd"[:n]
        ex = "x"
        for v in reversed(vs):
            ex = ("E", v, ex)
        prem = [("I", v) for v in vs] + [ex]
        for perm in itertools.permutations(vs):
            ls = [(f, "посылка", ()) for f in prem]
            cur, k = ex, n + 1
            for i, v in enumerate(vs):               # снимаем ∃ снаружи внутрь (правило 2)
                cur = cur[2]
                ls.append((cur, "2", (i + 1, k)))
                k = len(ls)
            for v in reversed(perm):                 # навешиваем ∀ изнутри наружу (правило 1)
                cur = ("A", v, cur)
                ls.append((cur, "1", (vs.index(v) + 1, k)))
                k = len(ls)
            assert check(ls, rules, prem) == [], ("18.04-004", n, perm)


# ---------------------------------------------------------------- 18.04-002 и 18.03-008: замена в ∧∨-контексте
def c_positive():
    # 18.04-002: F = ((∃a)P ∧ x) ∨ ((∃a)Q ∧ (∀a)R); F° = ((∀a)P ∧ x) ∨ ((∀a)Q ∧ (∀a)R)
    def ok(eP, aP, eQ, aQ, aR, x):
        F = (eP and x) or (eQ and aR)
        Fo = (aP and x) or (aQ and aR)
        return imp(imp(eP, aP) and imp(eQ, aQ), imp(F, Fo))
    assert taut(ok, 6), "18.04-002"

    # 18.03-008: (B1 ∧ B2) ∨ (B3 ∧ (B1 ∨ B4)) => (A1 ∧ A2) ∨ (A3 ∧ (A1 ∨ A4)) при Bi -> Ai
    def ok2(b1, b2, b3, b4, a1, a2, a3, a4):
        F = (b1 and b2) or (b3 and (b1 or b4))
        G = (a1 and a2) or (a3 and (a1 or a4))
        return imp(imp(b1, a1) and imp(b2, a2) and imp(b3, a3) and imp(b4, a4), imp(F, G))
    assert taut(ok2, 8), "18.03-008"


# ---------------------------------------------------------------- 18.05-013: медиана и функции двух букв
def c_18_05_013():
    vals = [0, 0.1, 0.25, 0.5, 0.7, 1]
    for x, y, z in itertools.product(vals, repeat=3):
        med = sorted([x, y, z])[1]
        assert max(max(min(x, y), min(x, z)), min(y, z)) == med
    # множество функций {x, y, min, max} замкнуто относительно min и max
    fs = [lambda x, y: x, lambda x, y: y, min, max]
    pts = list(itertools.product(vals, repeat=2))
    tabs = {tuple(f(*p) for p in pts) for f in fs}
    for t1, t2 in itertools.product(tabs, repeat=2):
        assert tuple(map(min, t1, t2)) in tabs and tuple(map(max, t1, t2)) in tabs
    assert len(tabs) == 4


# ---------------------------------------------------------------- § 6: классы как составы
U4 = range(4)


def subsets(u):
    u = list(u)
    return [frozenset(c) for r in range(len(u) + 1) for c in itertools.combinations(u, r)]


def c_18_06_001():
    U = frozenset(range(1, 5))
    A, Bc = frozenset({1, 2}), frozenset({3, 4})
    assert A | Bc == U and A != U and Bc != U       # A ∪ B универсален, A, B — нет
    assert not (A & Bc) and A and Bc                # A ∩ B пуст, A, B непусты
    # общее утверждение — перебором для n ≤ 3 на универсуме из 3 индивидов
    S = subsets(range(3))
    for n in (1, 2, 3):
        for cl in itertools.product(S, repeat=n):
            un = frozenset().union(*cl)
            it = frozenset(range(3)).intersection(*cl)
            assert (not un) == all(not c for c in cl)
            assert (it == frozenset(range(3))) == all(c == frozenset(range(3)) for c in cl)


def c_18_06_008():
    S = subsets(U4)
    for A, Bc, C in itertools.product(S, repeat=3):
        sub = A <= Bc
        assert sub == ((A & Bc) == A) == ((A | Bc) == Bc)
        if A <= Bc and Bc <= C:
            assert A <= C


def c_18_06_011():
    A, Bc, C = frozenset({1, 2}), frozenset({2, 3}), frozenset({3, 4})
    fam = {A, Bc, C}
    while True:
        new = {p & q for p in fam for q in fam} | {p | q for p in fam for q in fam}
        if new <= fam:
            break
        fam |= new
    # двойное дополнение состава не меняет: (d ∈ X) ⊣⊢ (d ∈ X̿)
    want = {frozenset(s) for s in [(), (2,), (3,), (1, 2), (2, 3), (3, 4), (1, 2, 3), (2, 3, 4), (1, 2, 3, 4)]}
    assert fam == want, sorted(map(sorted, fam))
    # объединения пересечений образующих
    gens = [A, Bc, C]
    meets = {frozenset.intersection(*c) for r in (1, 2, 3) for c in itertools.combinations(gens, r)}
    joins = {frozenset().union(*c) for r in range(1, len(meets) + 1) for c in itertools.combinations(meets, r)}
    assert joins == fam
    assert frozenset({1, 3}) not in fam and frozenset({2, 4}) not in fam and frozenset({1, 2, 4}) not in fam
    return fam


def c_18_06_014():
    # а) A ⊂ B, B и C не пересекаются, A и C пересекаются — нет модели ни на каком универсуме из ≤ 4 индивидов
    for n in range(1, 5):
        S = subsets(range(n))
        for A, Bc, C in itertools.product(S, repeat=3):
            assert not (A <= Bc and not (Bc & C) and (A & C))
    # б) модель на e1, e2, e3: A = {e1}, B = {e2}, C = {e1, e2}
    U = frozenset({1, 2, 3})
    A, Bc, C = frozenset({1}), frozenset({2}), frozenset({1, 2})
    assert A and A <= (Bc | C) and not (A & Bc) and C != U and (Bc & C)
    # в) A ∪ B универсален, A ⊂ C, B ⊂ C, C неуниверсален — нет модели
    for n in range(1, 5):
        S = subsets(range(n))
        full = frozenset(range(n))
        for A, Bc, C in itertools.product(S, repeat=3):
            assert not ((A | Bc) == full and A <= C and Bc <= C and C != full)


# ---------------------------------------------------------------- § 9: существование
def c_18_09_003():
    def ok(x, y, z, w):
        F = (x and not y) or ((not z) and (y or w))
        EF = (x and (not y)) or ((not z) and (y or w))          # E(sx)=x, ⌐E(sx)=~x
        NEF = ((not x) or y) and (z or ((not y) and (not w)))
        return EF == F and NEF == (not F)
    assert taut(ok, 4), "18.09-003"


def c_18_09_014():
    st = ("E", "N", "Q")  # E, ⌐E, ?E
    for n in range(1, 5):
        for ms in itertools.product(st, repeat=n):
            E = all(m == "E" for m in ms)              # акс. 4
            N = any(m == "N" for m in ms)              # акс. 5
            Q = (not E) and (not N)                    # акс. 6
            rhs = all(m != "N" for m in ms) and any(m == "Q" for m in ms)
            assert Q == rhs, ms
    # пример: (a, b, s(x ∧ ~y)), x и ~y истинны, ?E(a), E(b)
    ms = ("Q", "E", "E")
    assert all(m != "N" for m in ms) and any(m == "Q" for m in ms)


def c_18_09_015():
    lits = [(v, s) for v in "xyz" for s in (True, False)]   # (буква, положительна)
    vals = list(itertools.product(B, repeat=3))

    def ev(l, val):
        return val["xyz".index(l[0])] == l[1]

    targets = {
        "E_xy": lambda x, y, z: x or y,
        "N_build": lambda x, y, z: (not x) or y or z,
        "E_build": lambda x, y, z: not ((not x) or y),
    }
    found = {k: [] for k in targets}
    for r in range(1, 7):
        for mem in itertools.combinations(lits, r):
            Etab = tuple(all(ev(l, v) for l in mem) for v in vals)           # акс. 4 и 7
            Ntab = tuple(any(not ev(l, v) for l in mem) for v in vals)       # акс. 5 и 8
            if Etab == tuple(targets["E_xy"](*v) for v in vals):
                found["E_xy"].append(mem)
            if Ntab == tuple(targets["N_build"](*v) for v in vals):
                found["N_build"].append(mem)
            if Etab == tuple(targets["E_build"](*v) for v in vals):
                found["E_build"].append(mem)
    assert found["E_xy"] == []
    assert found["N_build"] == [(("x", True), ("y", False), ("z", False))]
    assert found["E_build"] == [(("x", True), ("y", False))]


# ---------------------------------------------------------------- 18.11-004: ⌐M по построению
def c_18_11_004():
    # формулы: буква | ("v", G, H) | ("&", G, H); факты ("nM", F) = ⌐M(sF)
    def ok_line(f, refs, facts):
        F = f[1]
        if F[0] == "v" and len(refs) == 2:          # акс. II справа налево
            return facts[refs[0]] == ("nM", F[1]) and facts[refs[1]] == ("nM", F[2])
        if F[0] == "&" and len(refs) == 1:          # акс. III справа налево (дизъюнкция по одному члену)
            return facts[refs[0]] in (("nM", F[1]), ("nM", F[2]))
        return False

    F = ("v", ("&", "x", ("v", "y", "z")), ("&", "y", "w"))
    prem = [("nM", "x"), ("nM", "y"), ("nM", "z"), ("nM", "w")]
    rest = [(("nM", ("v", "y", "z")), (2, 3)), (("nM", ("&", "x", ("v", "y", "z"))), (1,)),
            (("nM", ("&", "y", "w")), (2,)), (("nM", F), (6, 7))]
    facts = {i + 1: f for i, f in enumerate(prem)}
    for k, (f, refs) in enumerate(rest, 5):
        assert all(r < k for r in refs) and ok_line(f, refs, facts), k
        facts[k] = f
    assert facts[8] == ("nM", F)

    # общая часть — перебор всех ∧∨-формул глубины ≤ 2 над x, y, z: ⌐M всех букв даёт ⌐M(sF) по II, III
    def forms(d):
        if d == 0:
            return ["x", "y", "z"]
        sm = forms(d - 1)
        return sm + [(o, g, h) for o in "v&" for g in sm for h in sm]

    def derivable(G):
        return True if isinstance(G, str) else (derivable(G[1]) and derivable(G[2]) if G[0] == "v"
                                                 else derivable(G[1]) or derivable(G[2]))
    assert all(derivable(G) for G in forms(2))


# ---------------------------------------------------------------- § 12: случайность
def c_18_12():
    # 18.12-003: атомы X (= x), M (= M(s~x)), N (= ⌐M(s~x)); M и N несовместимы (доказано в решении)
    def ok(X, M, N):
        if M and N:
            return True
        C, nC, qM = X and M, X and N, (not M) and (not N)
        return imp(C, not nC) and imp(nC, not C) and ((X and not C and not nC) == (X and qM)) \
            and imp(not X, (not C) and (not nC))
    assert taut(ok, 3)
    # несовместимость M(s~x) и ⌐M(s~x) по определениям с. 72 — на всех конечных наборах состояний sa
    for k in (1, 2, 3):
        for x in B:
            for avs in itertools.product(B, repeat=k):
                nnx = not (not x)
                M = all(imp(a, not imp(a, nnx)) for a in avs)
                N = any(a and imp(a, nnx) for a in avs)
                assert not (M and N)
    # 18.12-002: лемма (y -> ~x) ⊢ (a -> ~~x) -> (a -> ~y)
    assert taut(lambda y, x, a: imp(imp(y, not x), imp(imp(a, not (not x)), imp(a, not y))), 3)
    # и следствие для M по определению с. 72 на конечных наборах
    for k in (1, 2, 3):
        for x, y in itertools.product(B, repeat=2):
            if not imp(y, not x):
                continue
            for avs in itertools.product(B, repeat=k):
                My = all(imp(a, not imp(a, not y)) for a in avs)
                Mnx = all(imp(a, not imp(a, not (not x))) for a in avs)
                assert imp(My, Mnx)


# ---------------------------------------------------------------- § 16: вероятности
def c_18_16():
    # 18.16-004
    p = [0.7, 0.4, 0.9]
    assert min(p) == 0.4 and max(p) == 0.9
    assert round(1 - min(p), 10) == 0.6 and round(1 - max(p), 10) == 0.1
    # 18.16-005: модель «все вероятности 1/2» и модели 0/1 удовлетворяют четырём правилам с. 76
    def sat(pv, pn, pa, po, px, py):
        return 0 <= px <= 1 and pa <= min(px, py) and po >= max(px, py) and pn == 1 - px
    h = 0.5
    assert sat(h, h, h, h, h, h)
    for x, y in itertools.product((0, 1), repeat=2):
        assert sat(None, 1 - x, min(x, y), max(x, y), x, y)
    for t in [i / 100 for i in range(101)]:
        assert max(t, 1 - t) >= 0.5 and min(t, 1 - t) <= 0.5
    # 18.16-008
    px, py = 0.6, 0.3
    lo = 1 - min(1 - px, 1 - py)       # p(~(~x ∧ ~y)) ≥ ...
    hi = 1 - max(1 - px, 1 - py)       # p(~(~x ∨ ~y)) ≤ ...
    assert round(lo, 10) == 0.6 and round(hi, 10) == 0.3
    assert 0.5 < lo and 0.35 > hi


# ---------------------------------------------------------------- 18.17-003: свойства отношений
def c_18_17_003():
    U = (1, 2, 3)
    R = {(1, 1), (1, 2), (2, 1), (2, 2)}
    sym = all((b, a) in R for (a, b) in R)
    tr = all((a, d) in R for (a, b) in R for (c, d) in R if b == c)
    refl = all((a, a) in R for a in U)
    assert sym and tr and not refl
    # общее: симметричное, транзитивное, каждый предмет в отношении с чем-то — рефлексивно (перебор на 3 элементах)
    pairs = [(a, b) for a in U for b in U]
    for r in range(len(pairs) + 1):
        for Rs in itertools.combinations(pairs, r):
            Rs = set(Rs)
            s = all((b, a) in Rs for (a, b) in Rs)
            t = all((a, d) in Rs for (a, b) in Rs for (c, d) in Rs if b == c)
            ser = all(any((a, b) in Rs for b in U) for a in U)
            if s and t and ser:
                assert all((a, a) in Rs for a in U)


# ---------------------------------------------------------------- § 18: сравнение
def cmp_rules():
    def C4(p):
        a, b = p
        return (">", a[1], b[2]) if a[0] == b[0] == ">" and a[2] == b[1] else None

    def C5(p):
        a, b = p
        return (">", a[1], b[2]) if a[0] == ">" and b[0] == "=" and a[2] == b[1] else None

    def C6(p):
        a, b = p
        return (">", a[1], b[2]) if a[0] == "=" and b[0] == ">" and a[2] == b[1] else None

    def C7(p):
        a, b = p
        return ("n", a[1], b[2]) if a[0] == b[0] == "n" and a[2] == b[1] else None

    def Df1(p):  # a = pb ⊢ a ⌐> pb
        (a,) = p
        return ("n", a[1], a[2]) if a[0] == "=" else None

    def Df2(p):  # a = pb ⊢ b ⌐> pa
        (a,) = p
        return ("n", a[2], a[1]) if a[0] == "=" else None

    def Df3(p):  # a ⌐> pb, b ⌐> pa ⊢ a = pb
        a, b = p
        return ("=", a[1], a[2]) if a[0] == b[0] == "n" and a[1] == b[2] and a[2] == b[1] else None
    return [("C4", 2, C4), ("C5", 2, C5), ("C6", 2, C6), ("C7", 2, C7),
            ("Df1", 1, Df1), ("Df2", 1, Df2), ("Df3", 2, Df3)]


def c_18_18():
    R = cmp_rules()
    # 18.18-004: транзитивность = p
    prem = [("=", "a", "b"), ("=", "b", "c")]
    lines = [(f, "посылка", ()) for f in prem] + [
        (("n", "a", "b"), "Df1", (1,)),
        (("n", "b", "a"), "Df2", (1,)),
        (("n", "b", "c"), "Df1", (2,)),
        (("n", "c", "b"), "Df2", (2,)),
        (("n", "a", "c"), "C7", (3, 5)),
        (("n", "c", "a"), "C7", (6, 4)),
        (("=", "a", "c"), "Df3", (7, 8)),
    ]
    assert check(lines, R, prem) == [], "18.18-004"
    # 18.18-007: цепочки длины ≤ 5 из > p и = p
    for n in range(2, 5):
        for rel in itertools.product((">", "="), repeat=n - 1):
            prem = [(r, f"a{i+1}", f"a{i+2}") for i, r in enumerate(rel)]
            how = closure(prem, R, limit=300)
            if ">" in rel:
                assert (">", "a1", f"a{n}") in how, rel
            else:
                assert ("=", "a1", f"a{n}") in how, rel
    # пример условия: a > pb, b = pc, c = pd, d > pe, e = pf ⊢ a > pf
    prem = [(">", "a", "b"), ("=", "b", "c"), ("=", "c", "d"), (">", "d", "e"), ("=", "e", "f")]
    lines = [(f, "посылка", ()) for f in prem] + [
        ((">", "a", "c"), "C5", (1, 2)),
        ((">", "a", "d"), "C5", (6, 3)),
        ((">", "a", "e"), "C4", (7, 4)),
        ((">", "a", "f"), "C5", (8, 5)),
    ]
    assert check(lines, R, prem) == [], "18.18-007"


def main():
    c_18_04_004()
    c_positive()
    c_18_05_013()
    c_18_06_001()
    c_18_06_008()
    c_18_06_011()
    c_18_06_014()
    c_18_09_003()
    c_18_09_014()
    c_18_09_015()
    c_18_11_004()
    c_18_12()
    c_18_16()
    c_18_17_003()
    c_18_18()
    print("OK")


if __name__ == "__main__":
    main()
