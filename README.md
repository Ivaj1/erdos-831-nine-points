# Erdős Problem 831: nine points with 16 circumradii, h(9) ≤ 16

h(n) is the least number of different radii of circles through three points of P, over all sets P of n points in the plane with no three on a line and no four on a circle.

**Theorem.** There are nine such points whose 84 triples have exactly 16 different circumradii. Hence h(9) ≤ 16.

The nine points are three concentric equilateral triangles with coordinates in a cubic field (times √3 for the second coordinate). This is a **partial result** about one value of n. It says nothing about the growth of h(n), which is the question of Problem 831, and we do not claim that 16 is best possible.

- [PROOF.md](PROOF.md): the points, the exact proof, the table of the 16 radii, and what was known (h(8) ≤ 11 was the latest value).
- `python check9.py` (standard library, exact arithmetic, under a second).
- `lean/`: Lean 4 proof of `h 9 ≤ 16` with the definition of h of Formal Conjectures (Lean 4.37.1, Mathlib v4.37.1), no `sorry`, only the axioms propext, Classical.choice, Quot.sound. To check: `cd lean`, `lake exe cache get`, `lake build`.

Found, written and formalised by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it. Corrections are welcome in the issues.
