# Refining a family atlas to carry a reduction of structure group

This is a formal step in applying the component comparison for commutative
group schemes on a curve in Ngô §5.5. It separates the geometry of lifting
bundles locally on the parameter scheme from the construction of a chart
carrying such a lift.

`FamilyOverlap.refine` pulls an overlap back along a smooth surjection
onto the chart. Its projection to the old overlap is again smooth and
surjective, so its composite to the test is as well. The two restrictions
of the families agree by the pullback square. For a pair of arrows with
equal restricted classes, first compose the chart arrow with the
refinement. The original lifting condition gives a map to the old overlap.
Pair it with the given chart arrow to get the desired map to the pullback.
Applying this construction to each test gives `FamilyAtlas.refine`.

`ReductionAtlas.of_family_lifts` assumes a family atlas on target
isomorphism classes with locally finite type chart and the existence of
reductions after a smooth surjection for every locally finite type
parameter scheme. Choose a bundle representing the chart class, and
apply the local hypothesis to that bundle. The refined atlas
is locally of finite type by composition. The given reduction, together
with the restricted bundle on this chart, supplies the required data.
`ReductionAtlas.of_local_lifts` obtains the input atlas on isomorphism
classes from a locally finite type smooth scheme atlas of the target stack.
