# Restricted weights and exterior counts

`realDiagonalCountWeights` proves `RealDiagonalCountWeightsStatement`. For a translation tensor basis index $x$ with $m$ pairs of exterior slots, restrict `translationIndexWeight x` to the coordinates of block $i$. If `realDiagonalCounts` gives ordinary count $P$ and dual count $D$ there, the resulting weight $w$ satisfies

\[
-m\le w_j\le m,\qquad \sum_j\max(0,-w_j)\le D,\qquad \sum_j w_j=P-D.
\]

These are the numerical constraints used in `RealDiagonalWeightSpectrum` before splitting a weight into strings. They follow from the occurrence formula of `RealSegmentTranslationEndpoints` and the separate counts of `RealDiagonalCountSpace`.

For each subset in an exterior slot, the block embedding identifies the local indices occurring in that subset with the subset filtered by block. Summing this cardinality identity over slots and interchanging sums gives the total occurrence count. Each coordinate is an ordinary occurrence number minus a dual occurrence number, so its negative part is bounded by the dual number. Summing gives the inequality and subtracting the two totals gives the trace. The coordinate bounds are those of `translationIndexWeight_bound` from `RealSegmentTranslationParabolicLine`.
