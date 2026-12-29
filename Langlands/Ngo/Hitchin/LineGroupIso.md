# Group schemes in a line frame

`GroupDilation.lineGroupIso` identifies two groups over a scheme $Z$
mapping to the line twisted base. The first group is the pullback of the
twisted group to $Z$. A line frame $e$ over $Z$ gives a coordinate for the
base point via the base chart. The second group is the pullback of the
original group along this coordinate.

For every scheme $T$ over $Z$, `readPoint` applies the base change
equivalence, then [`GroupDilation.coordEquiv`](CameralDiscChart.md) in the
restriction of $e$. By naturality of the [base chart](LineTwistChart.md),
`proj_chart` identifies the resulting base coordinate with the composite
through $Z$. This permits reindexing and applying the inverse base change
equivalence for the original group.

`readPoint_left` computes the underlying map using the chart of the total
space. Naturality of this chart and composition of frame restrictions prove
`readPoint_natural`. Applying `isoOfPoints` to these natural multiplicative
equivalences gives the group scheme isomorphism. On the identity test of
$Z$, `comp_isoOfPoints_hom` and the chart formula give
`lineGroupIso_section`, identifying the map on sections with the original
coordinate map in $e$.
