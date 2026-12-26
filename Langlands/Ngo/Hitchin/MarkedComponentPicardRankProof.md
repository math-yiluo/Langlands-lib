# Computing the ranks and both conductor formulas

`markedComponentPicardRank` proves `MarkedComponentPicardRankStatement`
for the map from the twisted group to the fixed torus on the marked
component. It assembles the comparisons in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§4.8–4.9 and 5.6.

1. Read affineness and smoothness of the fixed group from the hypotheses
   on the actual disc comparison. Apply `neutralNormPicard` to the
   component, the neutral norm presentation and the finite unramified
   fixed torus. Under the two geometric premises this gives a normalized
   unframed model with proper neutral component and finite étale sections.
2. `locallyConstantSections` converts those sections into the covering
   property on arbitrary tests. Use `geometricPicardRank` with the deck
   coordinates and the action in line frames provided by the twisted Weyl
   group. This identifies the global defect with the cameral value, gives
   the iff on the chart and provides the unframed and framed rank
   comparisons for every model. Substitute the equality of dimensions
   throughout the conclusion.
3. Apply `cameralDiscriminantSum` to the same twisted parameter and
   geometric point. Choose arcs supplied by its existence clause. Its
   support, conductor and sum identities yield the local relations and
   the first two sums. Apply `cameralConductorDegree` with
   `lineFrameDegree` to the additive identity for the total discriminant
   order. This gives the integer degree formula with the same support.
