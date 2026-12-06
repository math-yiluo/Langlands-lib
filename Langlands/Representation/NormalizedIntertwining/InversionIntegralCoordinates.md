# The standard intertwining integral in inversion coordinates

Mœglin–Waldspurger introduce the unnormalized operator \(M\) with the
self-dual Haar measure. Waldspurger gives the weak quotient integral and its
opposite-radical realization.
[Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1, p. 607](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/),
[Waldspurger, *La formule de Plancherel pour les groupes p-adiques*, §IV.1, pp. 277–278](https://doi.org/10.1017/S1474748003000082).

The Library specializes the quotient integral to inversion coordinates.
In `Basic`, `inversionMeasure` pushes the product of the one-entry additive
measures forward to the quotient. In
`isIntertwiningIntegral_iff_coordinates`, the quotient integrands are locally
constant. Substitution along the inversion-coordinate map transfers both
absolute convergence and the integral identity for each scalar test. The
Weyl representative shifts the evaluation argument and reindexes the target
tensor.

The embedded Levi is homeomorphic to the product Levi, so its smooth dual tests
pull back to smooth tests for the twisted block representation. The characters
of the unramified twists are trivial on the open product of the integral
matrix groups. Intersection with this subgroup gives the same smooth test
functionals for the untwisted representation. The parabolic half modulus is
also trivial there, giving `inducedEval_compactLevi_mul`.
