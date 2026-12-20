# Comparing ordinary sums on local Lie families

This module implements the passage from individual integrals to the
ordinary class sum in Waldspurger, *Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, §§7.1–7.3 and 8.4–8.5, in the compact
normalization of [OrdinaryMatching](OrdinaryMatching.md).

`LocalLieFamily.ComparisonData` collects the hypotheses on one family.
It requires the integral pinning and unit scalings, standard measures,
quasi-splitness of the Levi, and the Weyl order criterion for the full
centralizer in its pinning. The comparison theorems additionally assume
`WeightedFacetIndependenceStatement`, `OrdinaryKernelStatement` over
both fields, and the good residue characteristic and rank bounds.

* `LabelledChart.reconstructs` applies the reconstruction of the
  character action. `LabelledChart.equal_index` uses `labelledTorusIndex`
  twice. The two indices of the positive subgroups in the maximal
  compacts equal the same integer attached to the common graded label.
* `LocalLieFamily.compared_at_label` uses the two geometric charts and
  [OrdinaryEvaluation](OrdinaryEvaluation.md) to present the weights by
  one cocharacter function. `WaldspurgerGood.weyl_unit` supplies the
  invertibility needed for the torus computations. For each common
  coroot lift the individual comparison gives an equality using the
  two models' respective hyperspecial masses. Applying `facetTerm_eq`
  with both positive masses on the second field allows the first
  model's mass to be used throughout. `LabelledChart.compared` now
  gives the bijection, the normalized facet comparison and the
  equality of weights for corresponding classes.
* `compared_projected` starts with matching integral parameters before
  projection. It chooses a common representative of their label orbit.
  Each toral lift continues to represent the corresponding projected
  point, so one may use the character condition on that original lift.
  Existence of the required charts follows from the centralizer criterion.
* `compared_one` takes identity projections and the identity dual points.
  Both comparison results imply equality of the ordinary sums by
  `LieUnitFamily.Compared.value_eq`.
