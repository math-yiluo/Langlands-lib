# Proof of the reduction of the theorem over \(K\)

`Langlands.Geometry.Building.finiteGroupBuildingReduction` proves
`FiniteGroupBuildingReductionStatement.{u}`. Given the hypotheses of
`FiniteGroupBuildingStatement`, it takes the map \(\iota\) and its
`IsFixedPointEmbedding` from `FiniteGroupBuildingExistenceStatement`.
It specializes `UnramifiedZeroPointsMapStatement` to \(G\to C\to H\)
and invokes `IsFixedPointEmbedding.hasZeroParahoricComparison` for the
pointwise parahoric equality. For any other map with the fixed-point
and apartment properties, `IsFixedPointEmbedding.unique` gives
equality with \(\iota\).

`FixedPointEmbeddingProperties` gives the vertex and segment argument
for uniqueness and the fixer argument for the parahoric equality.
The two premises correspond to Theorem 12.7.1(1) and the consequence
of Lemma 11.5.1 and Proposition 11.5.4 explained in their statement
modules, in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023).
