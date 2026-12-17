# Comparing traces before auxiliary removal

`KPTraceCoverData.uncutComparison` proves `UncutComparisonStatement`.
In positive rank, take `RealizesTensor`, tame unit transfer and a
`MatchedTensor`. Use central cutoffs and compatible Haar measures as in
`RemovedComparisonStatement`, and take Haar measure on the positive split
factor. At one finite place assume regular semisimplicity of the linear
powers and covering projections wherever the corresponding tests are
nonzero. At a finite place in the matching set, use the scaled factors of
an `IntegralPair` with fixed scales giving `SelectedAt` with flag `False`
for every removal.

Assume the averaged operator traces exist separately for all local
variations `varyLinear` and `varyCover` at the selected place. Then the
covering and linear operator traces of the **original** averaged tests
agree.

This is a consequence of the local distribution identity and the adelic
comparison after removal. First `removedComparison` supplies a cut pair
on which the operator traces agree whenever they exist. By
`auxiliaryFamily` and `kpTraceSplitDistribution`, the two trace relations
under variation are graphs of conjugation-invariant distributions.
`KPTracePlace.removalDistribution` preserves the value of each such
distribution under the cut, with anti-genuine projection on the covering
side. The second projection has no further effect by `varyCover_projected`.
Consequently the original trace values also give traces for the cut pair,
so the comparison applies to them.
