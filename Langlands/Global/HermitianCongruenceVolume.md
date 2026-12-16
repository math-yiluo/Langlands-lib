# Compact open levels and the null-stabilizer measure

The condition on the first coordinate of `frameCongruenceLattice` gives
$P=\{x:ax\in I\}$. The displacement condition $u-1\in P$ defines
`frameLineCongruence` on the line isometry group. Expanding $uv-1$ proves
multiplicative closure by the weighted product hypothesis, and
$σ(u)a=au^{-1}$ proves inverse closure.

For a compact open $I$ and invertible $a$, both `frameLineCongruence` and
`frameCongruenceSubgroup` are compact open in the topological settings of
`isCompact_frameLineCongruence` and `isCompact_frameCongruenceSubgroup`.
Indeed $P=a^{-1}I$ is compact. On the line both the element and its inverse
lie in $P+1$, giving a compact bound in the closed embedding of units into
a product. For triples, the translated copies of $P\times I\times I$ bound
the three columns. `frameUnitary_columns` then gives pointwise bounds for
`exists_compact_frameUnitary`. The displacement tests are open by continuity
and an open subgroup is closed, so each compact bound yields compactness.

With the half-product hypothesis of `frameCongruenceSubgroup_null`,
`frameCongruenceSubgroup_null_mass` computes the mass of the preimage of the
triple subgroup in the null stabilizer. It is the line subgroup mass times
the shift mass of $P$ times the skew mass of $I\cap\{s:σ(s)=-s\}$. This
follows from `triangularGroupMeasure_box` in the chart `frameNullChart`.
Only s-finiteness of the shift and skew measures is required of the measures.
