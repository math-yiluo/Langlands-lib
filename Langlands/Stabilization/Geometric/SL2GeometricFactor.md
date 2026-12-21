# Geometric splitting for the diagonal torus of split $\mathrm{SL}_2$

`SL2GeometricFactor` states two computations for the diagonal inclusion
$T\to\mathrm{SL}_2$ over a number field $F$.

* For every finite set $V$ of places, `geometricPlaces` is the entire
  finite-place part of $V$. This concerns the canonical projection of
  relative heights in Arthur, *A stable trace formula III. Proof of the
  main theorems* (`arthur-stable-trace-formula-III`), pp. 23–24.
* The order `sl2WeylOrder F` is two, and its complex reciprocal is $1/2$.
  This is the coefficient in (2.8) and (3.13) of the same paper,
  pp. 24 and 41. The statement only concerns the places and the
  coefficient, independently of central data and test functions.

For the first assertion the homomorphism `diagonalInclusion` has
diagonalizable source of rank one. The computation is motivated by
invariance of its character lattice under extension of scalars and
triviality of the characters of the semisimple ambient group.

For the second assertion, Arthur, *On the transfer of distributions:
weighted orbital integrals*
(`arthur-1999-transfer-distributions-weighted-orbital-integrals`),
§1, p. 10, uses the normalizer modulo the Levi in the single-component
case. Over a commutative $F$-algebra $A$, `sl2Diagonal A` is the image of
$t\mapsto\operatorname{diag}(t^{-1},t)$ on $A^\times$. This is the
matrix description of `diagonalInclusion` by
`SpecialLinear.BinaryUpper.pointsEquiv_diagonalInclusion` and the
equivalence `diagonalTorusPointsEquiv` in
`Langlands.GroupScheme.SpecialLinearBinaryDiagonal`.

The relative index uses the normalizer of the diagonal subgroup of
$\mathrm{SL}_2(F)$. To compare with the algebraic normalizer, the
statement includes that each such normalizing matrix normalizes
`sl2Diagonal A` after base change to **every** commutative $F$-algebra
in the same universe. The converse test includes $A=F$. The two cosets
correspond to preserving the two coordinate lines individually or
interchanging them.
