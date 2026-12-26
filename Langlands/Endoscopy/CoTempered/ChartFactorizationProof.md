# Cutting the stages of a packet chart

This module proves `ChartFactorizationStatement`. The theorem
`chartFactorization` applies `chartFactorizationOf` to three results:
`middleParameters` (proof of `MiddleParametersStatement`),
`chartCuts` (proof of `ChartCutsStatement`) and `stageDescent` (proof of
`StageDescentStatement`). Together these implement the two parabolic
comparisons in the proof of Lemma 6.2.1 in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, §6.2,
pp. 104–105. One comparison merges the general linear factors. The other
separates the final factor from the preceding ones.

## Residual parameters are co-tempered

`PacketCoordinates.Row.coTempered` passes from the common block model
back to the parameter presented at the key of a row. Fix a block `b` of
the parameter and an element `d` of the Deligne factor. The comparison
`BlockModels.compare` gives, for every key, a change of basis `e` that
conjugates the table block at that key into the common model `ρ b`.
Evaluate it at the identity of the Weil group, at `d` and at the identity
of the Arthur factor. A matrix is the identity exactly when its linear map
`Matrix.toLin'` is the identity. Conjugation by `e` fixes the identity map
and is injective. So the block at any key is trivial at `d` exactly when
`ρ b` is. The row field `Row.co` states the condition at the base key, so
it holds at the row key as well. `PacketTable.coTempered_iff_blocks` then
gives co-temperedness of the parameter presented at that key. The source
row of each chart is at the residual key of its presentation. This gives
the first conclusion of the statement.

## The two operator inputs

`chartFactorizationOf` feeds `ChartCutsStatement` with four inputs:

* the `MiddleKeys` that `MiddleParametersStatement` gives for the table;
* the co-temperedness of residual parameters proved above;
* `ChartPermutations`, a normalized family of permutation operators for
  every chart with at least two general linear factors;
* `ChartDescent`, the stage maps for every direct, inner and outer triple
  of charts with matching residual keys and ordered blocks.

For `ChartPermutations`, the field `ChartAnalysis.merge` gives a merged
induction with closed block parabolic, the topological hypotheses and a
`PermutationRealization` whose operators satisfy `UntwistedGL.RowModel`.
`permutationDescent` turns the realization into a family `Q` of
permutation operators on the presentation whose merged data is the given
one. Each operator of `Q` is the linear map of the self-map of the
corresponding operator of the realization. Substituting this equality of merged data, the second
part of `UntwistedGL.consumer` applies. It uses the equal-exponent and
co-tempered row identities assumed in the statement and gives
`Q.Normalized`.

For `ChartDescent`, the field `ChartAnalysis.stage` gives the topological
hypotheses and a `StageRealization` of the triple. `StageDescentStatement`
turns it into the stage maps.
