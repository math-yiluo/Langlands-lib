# Changing Haar measures at a regular argument

The measure transported in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §2.8, p. 127, depends on the regular argument. The
following calculation permits use of a separate normalization at one
such argument before applying the covering comparison of §4.4.

For \(a>0\), `UnitQuotientMeasures.divide` replaces \(dh\) by
\(a^{-1}dh\) on the connected centralizer and \(d\nu\) by \(a\,d\nu\)
on the quotient. The ambient measure and the volume of the hyperspecial
subgroup stay fixed. The proof checks quotient compatibility by scaling
the subgroup average and cancelling the factors in the outer integral.

`Ordinary.divideStabilizer` multiplies the linear form on test functions
by \(a\). `IsUnitEvaluation.divide` changes both measure presentations
of a regular evaluation, preserving agreement on the original compact
open subgroup. The formula for integration with respect to a scalar
multiple of a measure accounts for the same factor \(a\) in the
distribution and in the scalar unit integral.

`InducedRegular.divideAt` retains the full Levi matching and selects a
singleton in its ambient regular range. The ordinary integral is scaled
as above. The auxiliary data, raw central averages and stable values
are kept fixed. The result is a new comparison datum at the selected
index, without any assertion that its two sums agree. The transfer
factors and component divisors are unchanged, so `divided_transfer`
pulls precisely \(a\) out of the transferred sum. In particular, taking
\(a\) to be the common largest compact volume on the row gives a
way to recover the original sum from compact-unit calculations.
