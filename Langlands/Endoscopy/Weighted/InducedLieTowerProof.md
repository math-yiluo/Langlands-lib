# Comparing the induced regular Lie towers

`InducedLieDiagram.Realization.supported` applies the support test of the
ordinary unit family at the restricted parameter. `ParameterRestriction.integral_iff`
then gives integrality of the original parameter.

For `inducedLieTower`, restriction identifies the two character lattices, so
the rank bound holds at every node. `regularLabelling` in the two fields
supplies the labellings in `RegularParameter.Matches.restrict`. Hence the
initial match induces a match at each node. The other direction of
`integral_iff` shows that the comparison hypothesis applies there.

For a fixed integral match, the Weyl order is a unit by the original rank
bound. `RegularLieTower.compactRatio_eq_of_matches` therefore gives equality
of the maximal compact volumes in the two reduction measures. Choose families
of measures from `exists_reductionMeasures`. The equality relation on the
occurring subsystems matches the recursions, using the identity on all proper
lift classes and the same indices. At each pair of equal nodes the ordinary
comparison supplies a bijection of rational classes and a facet comparison
with standard compact measures. `LieSumData.FacetComparison.to_reduction`
uses the equality of compact volumes to convert this comparison to the chosen
reduction measures with remaining factor one. This provides every conjunct
of `ComparedAtFacet`.

`inducedLieTower` declares its universe parameters explicitly, in the order
in which `InducedLieTowerStatement` lists them, and fixes the universes of
the based datum, the diagram and the two realizations in its binders
accordingly.
