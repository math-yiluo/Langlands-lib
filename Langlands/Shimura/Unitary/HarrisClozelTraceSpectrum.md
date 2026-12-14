# A fixed spectrum for traces of varying tests

`TraceSpectrum` fixes an irreducible Hilbert sum in the canonical automorphic
space together with local and archimedean factors on each summand, for a
family of compact open levels of volume one off a finite set $S$. Its level
hypotheses include uniform integrality and eventual membership of each adelic
point. `nonempty_traceSpectrum` gives such data for compact canonical quotient
under the indicated measure, level and local topology assumptions. It combines
`canonicalCompactL2Decomposition` with
`groupSchemeL2ExactRestrictedTraceFactorization`.

For an integrated action composed on the right with any bounded operator,
`weight` records the trace of the compression to an irreducible summand.
The weights are summable for trace class compositions by the Hilbert sum
trace formula. `character` is the local multiplicative character of
`HarrisClozelSummandScalar`, with the same involution identity and uniform
bound.

## Trace variation and support

`TraceSpectrum.hasSum` adjoins corner tests at a finite set $T$ disjoint
from $S$. When the local fixed dimensions at $T$ are at most one, the trace
of the extended trace class composition is the sum of the initial weights
multiplied by the products of the character values at $T$. This follows by
applying `hasSum_traceMoments` with `placeHeckeOperator_corner`.

`fixedDim_eq_one_of_weight_ne_zero` detects the fixed line at any place
outside $S$ where the fixed dimension is at most one. Indeed, adding a
normalized indicator there gives the same test. If the dimension were zero,
the indicator would act by zero on the summand. Comparing the resulting
compression trace with itself using the scalar zero would force its weight
to vanish. This proof applies even when the bounded operator on the right
moves the summand.
