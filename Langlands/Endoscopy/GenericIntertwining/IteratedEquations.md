# Whittaker equations from scalar iterated integrals

This module applies `IteratedProbe` to the two nonarchimedean equations
of AGIKMS v3 Theorem 1.8.1. It uses the compact model for the
unnormalized same-Levi family, the normalization of §1.7 and Appendix
A.6, and the reflected-line hypotheses of `RegularFrame`.

`CellData` records multiplicity one at zero, the compact open part of
the Jacquet cell, smooth inflation at zero and an inducing vector
detected by the Levi functional. `Calculations` asks for the scalar
calculation of `IteratedProbe` on these data at a set of points in the
Weyl convergence region accumulating in the Jacquet continuation domain.
The scalar in the two applications is the product of the inversion
coefficients of the specified table. The hypotheses include the
transport of the table, an enumeration without repetitions of the
inversions, and realization of the ordered entry by the unnormalized
same-Levi integral in that region.

For `ordinary_of_iterated`, the height data give flat extensions at
every parameter on the pulled-back target. Left translation by the
Weyl representative transports them to the actual target since the
representative belongs to the compact subgroup. Push the measure
forward by the corresponding quotient map. The scalar calculation
then gives a single flat comparison, to which `ordinary_of_probe`
applies.

For `exceptional_of_iterated`, the source of the scalar calculation
is the representation transported by \(\varepsilon\). Its Weyl lift is
\(w_0\varepsilon^{-1}\). Pull the preceding measure back by the
homeomorphism of quotients induced by identity on representatives.
Composition of the two inverse maps cancels, so the residual integral
realizes the operator obtained by undoing the source translation.
The discrepancy of these representatives is one, so the alignment of
targets preserves all section values and transports flat extensions.
`exceptional_of_probe` returns the comparison for the original
normalized operator with \(L(\varepsilon)\) on the source side.

The statements are conditional reductions. They do not supply the
scalar calculation, Plancherel and adjunction data, continuation, or
the identification of the inversion coefficients with local factors
for a given inducing representation.
