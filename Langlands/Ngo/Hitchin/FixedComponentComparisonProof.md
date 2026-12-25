# Comparison on a marked split cameral component

`fixedComponentComparison` proves `FixedComponentComparisonStatement`.
It gives the map of group schemes used before the Picard comparison
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.8.2,
4.8.4 and 4.9.1 (printed pp. 68–69).

Nonemptiness of the regular open supplies adapted line frames on the
geometric curve. Their evaluation extends `cameralLineChart` and respects
the deck action. This choice is made once for the parameter and hence
works simultaneously for every marked component.

The toral cover theorem gives finiteness of the twisted cover, which
is étale over the regular locus. The split cover is Noetherian since
it is locally of finite type over the geometric point and quasi-compact.
For a component marked over the regular locus, `SplitComponent.curve`
gives the curve properties, including finiteness, flatness and finite
presentation of the projection. Restricting units along this projection
then gives a smooth affine group scheme.

Choose a basis of cocharacters and take the corresponding power of the
unit group. Deck compatibility gives a map into its stabilizer fixed
group. Its composite with the fixed group inclusion is a chart map
because the evaluation extends the chart. The twisted Weyl torsor
theorem supplies simple transitivity and the outer section supplies
the splitting. Thus `isIso_regular_of_chartMap` applies on the regular
open.

Affineness and smoothness of the centralizer follow by base change.
The fixed group is affine. If the stabilizer order is invertible in the
geometric field, it remains invertible in the global functions on the
curve, so `fixedGroup_smooth` gives smoothness. Independently, if the
fixed torus is finite and formally unramified, the component theorem
`fixedGroup_finiteEtaleSections` gives finite étale sections.
