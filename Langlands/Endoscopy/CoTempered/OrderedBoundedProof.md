# Ordered charts on the bounded packet table

`orderedBounded` proves [OrderedBoundedStatement](OrderedBounded.md).
It constructs [OrderedSwap.ChartData](StarPowerApplication.md) on the
restriction to degree at most `G.degree`, using the specified operator
models and reflections. The comparison results in `OrderedBounded.Lemmas`
and the geometric and operator hypotheses in `OrderedBounded.Data` remain
inputs to this reduction.

## The identity parabolic on an outer row

For a co-tempered key `x`, [InRange](PacketCharts.md) requires `x.G = G`
or strictly smaller degree. The terminal comparison also covers groups
of the same degree distinct from `G` when [Outer](OrderedSwap.md) holds,
that is, in the even orthogonal case away from the split zero endpoint.
The second alternative of `Needed` supplies the parabolic hypotheses on
these extra rows for presentations with zero general linear blocks.

Fix such an outer row anywhere within the degree bound and let `X` be its
source in the bounded family. In `OrderedBounded.terminal`, take the
[whole-group presentations](../Classification/LocalIntertwining.md) `p`
at `x` and `q` at `X.swap.original`. Each has its own key as residual
key and has no general linear blocks. The operator realization for `p`
therefore gives second countability of the group at `x` itself. Local
compactness gives σ-compactness, so its locally finite Haar measure is
regular.

The residual source for `p` is `X`. Assignment gives an equivalence of
occurrences respecting labels and pairings, as required by
[AssignedBy](AubertRestriction.md). Apply `Data.pairs` to `p` and `q`
with this equivalence. The residual equality holds by definition and
there are no block indices to check. The connected alternative would put
every element in the identity subgroup, including the element outside it
specified by the reflection. Thus the [index-two comparison](OrderedDescent.md)
holds. Its terminal complex, center ranks, subgroup Haar measure and
label terms for every old occurrence give [OrderedTerminal.Terms](OrderedTerminal.md).
The degree of the label terms may vary with the occurrence.

## From the restricted inputs to the charts

`OrderedBounded.analysisData` retains the given duality. For each
representative it applies the second part of
[OrderedCutModelsStatement](OrderedCutModels.md) to the chosen geometry
and common orbital triples, using the table presentations and the ordinary
catalog when applicable. This gives `Inputs` and `OriginalRows` for the
same cuts. The preceding argument supplies the terminal field. For the
operator and pair fields, the first alternative of `Needed` applies to
every presentation in range, preserving the one-block realization on the
original side.

The main theorem uses the canonical local field structure on the common
field and obtains characteristic zero from its algebra over the base
$p$-adic field. [StarBoundedFamilyStatement](StarBoundedFamily.md)
transports the assignment supplied by the row models.
[StarComponentInputsStatement](StarComponentInputs.md) restricts the
packet and component-tempered inputs at the bound `G.degree`. The trivial
endpoint applies directly, and the second part of
[ComponentOrderedFibersStatement](ComponentOrderedFibers.md) transfers the
tempered even action using the component-tempered input and table pairings.

With these hypotheses [OrderedAnalysisStatement](OrderedAnalysis.md)
gives `ChartAnalysisData` on the bounded system. Finally,
[OrderedComparisonStatement](OrderedComparison.md) combines this with the
original packet inputs, pairings, even action, row models, common twist
and Weil choices to give the required charts for the same models and
reflections.
