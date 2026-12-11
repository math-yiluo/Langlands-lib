# Operator identities for `𝔰𝔩_2`-strings

`Langlands/Representation/Archimedean/GLPRVSl2.lean` proves elementary identities in an
associative `ℂ`-algebra `A` and its modules. They serve the finite-dimensionality and
simplicity results for the quotients `Q(ξ)` of lower Verma modules of `𝔤𝔩_n(ℂ)`
(`GLPRVLowestFinite`, `GLPRVLowestCore`).

## Contents

- `pow_mul_of_ad_cube`: if `b = [x, [x, y]]` commutes with `x`, then
  `x^(N+2) y = y x^(N+2) + (N+2) [x, y] x^(N+1) + ((N+2)(N+1)/2) b x^N`. This is the commutator
  identity of Humphreys, §21.4, Lemma (p. 116), in the case where `(ad x)^3 y = 0`. The module
  `GLPRVLowestBasic` uses it to show that the vectors killed by a power of `x` are stable
  under `y`.
- `x_mul_y_pow_smul`: let `(x, y, h)` satisfy `[x, y] = h` and `[h, y] = -2y`, and let `u` be
  primitive, that is `x u = 0` and `h u = c u`. Then
  `x y^(t+1) u = (t+1)(c - t) y^t u`. These are the string formulas of Humphreys, §7.2, Lemma
  (p. 32), up to normalization.
- `primitive_string`: let `u ≠ 0` be primitive and suppose `y^N u = 0` for some `N`. Then
  `c = m` for a natural number `m`, with `y^t u ≠ 0` for `t ≤ m` and `y^(m+1) u = 0`.

## Proof

The first identity is proved by induction on `N`. The second is proved by induction on `t`,
using the companion identity `h y^t u = (c - 2t) y^t u`. For the third, let `m + 1` be the
least `N` with `y^N u = 0`. Taking `t = m` in the second identity gives `(m+1)(c - m) y^m u = 0`
with `y^m u ≠ 0`, so `c = m`.

## Source

J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in Mathematics 9, Springer: §7.2, Lemma (p. 32) and §21.4, Lemma (p. 116).
