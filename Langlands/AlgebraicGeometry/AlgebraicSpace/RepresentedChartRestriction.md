# Restricting a chart to a representable target

`restrictedChartHom` sends a scheme chart of a presheaf to the
corresponding scheme morphism after restriction to a base where the
presheaf is represented. The pullback adjunction identifies evaluation
of the restricted chart with evaluation of the original chart on the
adjoint point. This formula proves compatibility with a morphism between
chart sources. Étaleness follows from restriction of the relative
morphism property and the Yoneda comparison.

The universal point of the represented target also gives a chart
over the original base. The pullback along it is represented by
the restricted chart source. A test point in this pullback has a
map to the represented target, hence a structure map to the
restricted base. On that base the pullback adjunction and the
representing equivalence give its unique lift.

For a group-valued presheaf, `representedGroup` gives the group object
structure determined by the representing equivalence.
`representedGroupHom` verifies that the equivalence respects the group
law on each test scheme by evaluating the product and using naturality
along the two product projections.
