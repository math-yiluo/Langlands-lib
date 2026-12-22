# The signed comparison on a common cutoff

`KPTraceCoverData.signedOrdinaryPeriod` integrates the ordinary diagonal for
the signed source, the selected finite tests extended by units, and the
outside word. `signedPeriodDifference` subtracts the covering period multiplied
by the covering degree and multiplies this difference by `jointMomentScale`.
Both periods use the same cutoff in the ordinary quotient. No normalization
constant for either discrete trace enters this geometric expression.

`signedComparison_of_periods` gives a genuine trace and `HasNormalizedComparison`
for one signed pair. It assumes the ordinary fixed-level trace-class bound, a
common compact pointwise exhaustion with the ordinary expansion, a covering
period model with projection measure, radial models and split scalar matching,
and smooth level bounds. For each selected match it needs the covering
continuous lines at the empty word and `SpectralAsymptotic` with zero discrete
term for the geometric discrepancy. The theorem does not derive these last
two inputs from local matching.

The proof chooses the trace from `isGenuineTrace_signed`. The selected matches
give the finite matching, Schwartz and unit conditions used by
`HasOrdinaryPeriodExpansion.signed`. On the other side,
`signedCoverTest_spectralAsymptotic` supplies the covering expansion.
`HasNormalizedComparison.of_periods` combines these with the discrepancy.
Writing $d$ and $z$ for the nonzero ordinary and covering normalizations,
respectively, it uses the single multiplier $n d / z$ on the genuine trace.
Thus a single choice works for every finite match and every word.
