# Ranges and kernels after flattening an adjacent segment exchange

Each segment is built from an irreducible admissible discrete-series
inducing block over the chosen field ℝ or ℂ. Suppose two adjacent
segments have unseparated endpoints and assume the endpoint criterion for
irreducibility of induced pairs of segment quotients in Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.7, printed pp. 624–632. Put these
segments in one coarse block, keep each other segment in its own block, and
sort the fine data within each group by decreasing real exponent. From
this grouped source there are regular normalized values to the two reversal
targets.

`DiscreteSeriesGroupedRangeStatement` assumes regular normalized reversal
values from both consecutive segment lists, with their inner values. It gives
equal kernels for the two values from the grouped source and identifies each
of their ranges with the corresponding consecutive reversal range.
`discreteSeriesGroupedSorting` supplies the regular grouped values.
The source and target orders within each group identify the target inducing
data by multiplication of permutations. The local equalities of
`discreteSeriesGroupedLocal` then give the full range equalities by
`discreteSeriesSpectatorShuffle` and the kernel equality by
`discreteSeriesInternalNormalizedKernel`.

This is a derived comparison for the reordering step in Lemma I.8(ii),
printed pp. 634–635. It holds over ℝ and ℂ.
