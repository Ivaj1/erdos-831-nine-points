#!/usr/bin/env python3
"""Exact check of h(9) <= 16 (Erdos problem 831). Python 3 standard library only, no floats.

K = Q[v]/(v^3 - 18 v + 26), a field because the cubic has no rational root.
An element a + b v + c v^2 is a triple of Fractions; equality in K is equality of triples.
A point is (X, Y) in K^2 and stands for the real point (X, sqrt(3) Y), v being any real root.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations

def mul(a, b):
    r = [Q(0)] * 5
    for i in range(3):
        for j in range(3): r[i + j] += a[i] * b[j]
    for k in (4, 3):                       # v^3 = 18 v - 26
        r[k - 2] += 18 * r[k]; r[k - 3] -= 26 * r[k]
    return tuple(r[:3])
def add(*xs): return tuple(sum(t) for t in zip(*xs))
def sc(q, a): return tuple(Q(q) * t for t in a)
def sub(a, b): return add(a, sc(-1, b))
ZERO = (Q(0),) * 3
def el(a, b, c, d=1): return (Q(a, d), Q(b, d), Q(c, d))
def inv(a):
    assert a != ZERO
    # solve a*x = 1 : columns are a, a v, a v^2
    cols = [mul(a, e) for e in ((Q(1), Q(0), Q(0)), (Q(0), Q(1), Q(0)), (Q(0), Q(0), Q(1)))]
    m = [[cols[j][i] for j in range(3)] + [Q(int(i == 0))] for i in range(3)]
    for i in range(3):
        p = next(k for k in range(i, 3) if m[k][i] != 0); m[i], m[p] = m[p], m[i]
        m[i] = [t / m[i][i] for t in m[i]]
        for k in range(3):
            if k != i: m[k] = [s - m[k][i] * t for s, t in zip(m[k], m[i])]
    x = tuple(m[i][3] for i in range(3)); assert mul(a, x) == (1, 0, 0); return x

# ---- the cubic is irreducible: a rational root would be an integer dividing 26
assert all(s * d ** 3 - 18 * s * d + 26 != 0 for d in (1, 2, 13, 26) for s in (1, -1))

# ---- the nine points: three vertices and their rotations by 120 and 240 degrees
def rot(p):                                # (X, r3 Y) -> (-(X+3Y)/2, r3 (X-Y)/2)
    X, Y = p; return (sc(Q(-1, 2), add(X, sc(3, Y))), sc(Q(1, 2), sub(X, Y)))
A = (el(1, 0, 0), el(0, 0, 0))
B = (el(-1, 1, 0, 2), el(1, -1, 0, 6))
C = (el(11, -1, -1, 9), el(-5, 2, 0, 9))
P, names = [], []
for nm, p in zip("ABC", (A, B, C)):
    for k in range(3): P.append(p); names.append(nm + str(k)); p = rot(p)
    assert p == P[-3]
assert len(set(P)) == 9

def det2(p, q, r):                         # twice the signed area divided by sqrt(3)
    a, b, c, d = sub(q[0], p[0]), sub(q[1], p[1]), sub(r[0], p[0]), sub(r[1], p[1])
    return sub(mul(a, d), mul(b, c))
def nrm(p): return add(mul(p[0], p[0]), sc(3, mul(p[1], p[1])))
def dist2(p, q): return nrm((sub(p[0], q[0]), sub(p[1], q[1])))
def det3(M):
    t = ZERO
    for s, (i, j, k) in ((1, (0, 1, 2)), (1, (1, 2, 0)), (1, (2, 0, 1)), (-1, (0, 2, 1)), (-1, (1, 0, 2)), (-1, (2, 1, 0))):
        t = add(t, sc(s, mul(mul(M[0][i], M[1][j]), M[2][k])))
    return t

T = list(combinations(range(9), 3))
assert len(T) == 84 and all(det2(*(P[i] for i in t)) != ZERO for t in T)
print("no three collinear: 84 determinants nonzero")
F = list(combinations(range(9), 4))
for f in F:
    o = P[f[0]]; rows = []
    for i in f[1:]:
        u = (sub(P[i][0], o[0]), sub(P[i][1], o[1])); rows.append((u[0], u[1], nrm(u)))
    assert det3(rows) != ZERO
print("no four concyclic: %d determinants nonzero" % len(F))

# ---- radii, route 1: R^2 = |pq|^2|pr|^2|qr|^2 / (4 (2*area)^2) with 2*area = sqrt(3) det2
def R2_a(p, q, r):
    D = det2(p, q, r)
    return mul(mul(mul(dist2(p, q), dist2(p, r)), dist2(q, r)), inv(sc(12, mul(D, D))))
# ---- radii, route 2: solve for the circumcentre and measure its distance to all three points
def R2_b(p, q, r):
    a, b = (sub(q[0], p[0]), sub(q[1], p[1])), (sub(r[0], p[0]), sub(r[1], p[1]))
    na, nb = nrm(a), nrm(b); i = inv(sc(2, sub(mul(a[0], b[1]), mul(a[1], b[0]))))
    # centre p+(x, sqrt3 y): 2(a0 x + 3 a1 y) = |a|^2, 2(b0 x + 3 b1 y) = |b|^2
    c = (add(p[0], mul(i, sub(mul(na, b[1]), mul(nb, a[1])))),
         add(p[1], sc(Q(1, 3), mul(i, sub(mul(nb, a[0]), mul(na, b[0]))))))
    s = {dist2(c, z) for z in (p, q, r)}; assert len(s) == 1; return s.pop()
cls = {}
for t in T:
    pts = [P[i] for i in t]; r = R2_a(*pts); assert r == R2_b(*pts); cls.setdefault(r, []).append(t)
print("distinct circumradii:", len(cls))
assert len(cls) == 16 and sum(map(len, cls.values())) == 84

def show(a):
    s = "%s + %s v + %s v^2" % a; return s
print("  R^2 (element of Q(v))                         multiplicity, triples")
for r, ts in sorted(cls.items(), key=lambda z: (len(z[1]), z[0])):
    print("  %-44s %2d  %s" % (show(r), len(ts), " ".join("".join(names[i] for i in t) for t in ts)))
# ---- negative control: moving one point slightly must break the count
P2 = list(P); P2[0] = (add(P[0][0], el(1, 0, 0, 10 ** 9)), P[0][1])
assert len({R2_a(*(P2[i] for i in t)) for t in T}) > 16
print("negative control passed\nALL CHECKS PASSED: h(9) <= 16")
