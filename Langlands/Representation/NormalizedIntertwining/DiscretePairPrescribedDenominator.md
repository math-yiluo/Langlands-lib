# A cut denominator for the two-block unnormalized operator

`Unnormalized.exists_discretePairPresentation` gives a rational presentation
of the unnormalized reversal for two irreducible admissible segment heads
of equal cuspidal rank, with unitary cut phases. Its denominator evaluates
to the relative central cut polynomial times an everywhere nonzero regular
multiplier.

The compatible inversion measures and coefficient growth bound give a decay
region with full integral domain. The segment heads supply the quotient
hypotheses of `Unnormalized.discretePairCompactNumerator`, which shows that
the cut clearing function makes the compact integral polynomial there.
By `discretePairCompactDenominator_eval`, the clearing function specializes
to the cut polynomial times a power of the nonzero open-cell scalar.
Every cut root has real gap \(i-(t+t')\), where \(i\) is a nonnegative
grade below the smaller segment length and \(t,t'\) are the segment
half-lengths. The clearing function is therefore nonzero when the real gap
exceeds the smaller segment length. The prescribed-denominator continuation
then gives the claimed presentation with the open-cell scalar power as
the multiplier.
