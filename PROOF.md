# Nine points with exactly 16 circumradii: h(9) ≤ 16 (Erdős Problem 831, partial result)

For a finite set P in the plane, let r(P) be the number of different radii of circles through at
least three points of P. Let h(n) be the minimum of r(P) over all n-point sets P with no three
points on a line and no four on a circle. Problem 831 asks for the growth of h(n). This note does
not address the growth.

**Theorem.** There is a set P of nine points in the plane, no three collinear and no four
concyclic, whose 84 triples determine exactly 16 different circumradii. Hence h(9) ≤ 16.

## Construction

Let v be any real root of v³ − 18v + 26 = 0, for instance v = −4.8350… (the cubic is 26 at v = 0
and −9 at v = −5). It has no rational root (a rational root would be one of ±1, ±2, ±13, ±26, and
none works), so it is irreducible, and 1, v, v² are linearly independent over Q. Put K = Q(v).

Write [X, Y] for the point (X, √3·Y). Take

    A = [1, 0],   B = [(v−1)/2, (1−v)/6],   C = [(11−v−v²)/9, (2v−5)/9]

and let P consist of A, B, C and their rotations by 120° and 240° about the origin. In these
coordinates the rotation is [X, Y] ↦ [−(X+3Y)/2, (X−Y)/2], so all nine points have X, Y in K.
So P is three concentric equilateral triangles.

## Proof

For points p, q, s write D(p,q,s) = (X_q−X_p)(Y_s−Y_p) − (Y_q−Y_p)(X_s−X_p), an element of K.
Twice the signed area of the triangle is √3·D. Squared distances are |p−q|² = (X_p−X_q)² + 3(Y_p−Y_q)²,
also in K. Every step below is a finite computation in K. Since 1, v, v² are independent, two
elements a+bv+cv² are equal exactly when their coefficients are equal, so no numerical
approximation is needed.

1. *No three collinear.* D ≠ 0 for each of the 84 triples.
2. *No four concyclic.* Four points p, q, s, t, no three collinear, lie on a circle if and only if the 3×3
   determinant with rows (X_z−X_p, Y_z−Y_p, |z−p|²), z = q, s, t, vanishes. It is nonzero for
   each of the 126 quadruples.
3. *Radii.* From R = abc/(4·area), R² = |pq|²|ps|²|qs|² / (12·D²), an element of K. Computing it
   for the 84 triples gives exactly the 16 elements below. They are pairwise different, and
   R > 0, so there are exactly 16 radii. ∎

The rotation reduces step 3 by hand to 30 triples: A₀A₁A₂, B₀B₁B₂, C₀C₁C₂ and 27 orbits of size 3.

| R² | triples | R² | triples |
|---|---|---|---|
| 1 | 1 | (−11+v+4v²)/9 | 6 |
| (1−2v+v²)/3 | 1 | (355−65v+46v²)/507 | 6 |
| (16−8v+v²)/9 | 1 | (235−203v+52v²)/81 | 6 |
| (−383+142v+46v²)/3 | 3 | (73−14v−2v²)/9 | 6 |
| (4−2v+v²)/12 | 3 | (37−5v−2v²)/3 | 6 |
| (385−386v+139v²)/867 | 3 | (1+v+v²)/3 | 9 |
| (577−68v−38v²)/3 | 3 | (7−5v+v²)/3 | 9 |
| (10−5v+v²)/6 | 12 | (37−32v+7v²)/3 | 9 |

The triples add up to 3·1 + 4·3 + 5·6 + 3·9 + 12 = 84.

## Checks

* `python3 check9.py` (standard library, exact rational arithmetic, under one second). It checks
  irreducibility and the 84 and 126 determinants. It computes every R² in two ways: by the formula
  above, and by solving for the circumcentre and measuring its distance to all three points. It
  prints the 16 classes with their triples and includes a negative control.
* `lean/E831.lean` (Lean 4.37.1, Mathlib v4.37.1): a proof of `Erdos831.h_nine_le : h 9 ≤ 16`,
  with no `sorry`. The definitions are copied from the Formal Conjectures file for Problem 831.
  `#print axioms` gives `propext, Classical.choice, Quot.sound`. To check: `cd lean`, `lake exe cache get`,
  `lake build` (the file itself takes about one minute). It proves "at most 16". "Exactly 16" is checked
  by the Python program only.

## What was known

* h(4) = 1 (E. Szekeres, reported by Erdős, 1975).
* C. Vander Galien, *Small values of the minimum number of distinct circumradii*, v1.0.3, December
  2026 (https://doi.org/10.5281/zenodo.24939293): h(5) = 4, h(6) = 5, h(7) = 8 and 8 ≤ h(8) ≤ 16,
  the 16 coming from a lattice example of sallerk. The seven-point example there is two concentric
  equilateral triangles with their centre. The construction here uses the same threefold symmetry
  with three triangles and no centre.
* https://github.com/backlands420/erdos-831-eight-points (21 December 2026): h(8) ≤ 11.
* For large n: ⌊n/2⌋ ≤ h(n) ≤ n² exp(O(√log n)), with credits in Vander Galien's paper, and claimed
  refinements at https://github.com/srfahd/erdos-831.

None of these papers was rechecked here, and the theorem uses none of them. If Vander Galien's
h(7) = 8 is right, then 8 ≤ h(9) ≤ 16, because h is nondecreasing.

Searches on 22 December 2026 (web, arXiv, Zenodo, GitHub, erdosproblemaday.com) found no stated
upper bound for h(9). The thread of Problem 831 at erdosproblems.com, read the same day, has examples only up to n = 8.

## Not claimed

* That 16 is optimal. A numerical search over sets with threefold symmetry repeatedly stopped at
  16. That is evidence about the search, not a lower bound.
* Anything about the growth of h(n).

## How it was found

Hill climbing over three concentric equilateral triangles (four real parameters), solving four
radius equalities at a time by Newton's method, then integer relations to identify the cubic field.
