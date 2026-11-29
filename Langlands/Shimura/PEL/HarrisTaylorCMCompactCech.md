# Actual Čech data for compact Tate-normalized Harris CM matching families

Use the coproduct of the connected locally Noetherian tests as the covering
scheme. Étaleness of each chart map gives étaleness of the coproduct map.
Joint surjectivity of the chart family gives surjectivity of that map.
Disjoint polarized assembly gives an abelian scheme and a polarization over
the coproduct. Their restrictions recover the local compact representatives
and their doubled primitive polarizations.

Two maps from a connected locally Noetherian scheme to two charts with equal
composites to the base induce the same structure over `Spec F`. Relative dual
existence and geometry give admissibility of this common test. Compatibility
of the original classes in the connected unpointed presheaf gives an integral
overlap witness. `chartWitnessAt` gives this witness at the specified geometric
point. `chartIsoAt` takes its group isomorphism at the identity-composite
presentation of a chosen geometric point.

Geometric-point Hom faithfulness and geometric coarse rigidity at the given
level identify the integral comparisons. Composition applies the resulting
overlap identity to three chart maps with a common composite. Restriction
uses the pullback comparison for a further connected locally Noetherian test
with its pulled-back structure map. `coverIsos` conjugates the chart
isomorphisms by the component comparisons. With étaleness of each chart map,
`coverDatum` uses the connected components of the double and triple overlaps
to give the actual group-scheme Čech datum.
