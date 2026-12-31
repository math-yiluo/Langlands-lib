# Ordered packet charts from measured orbit maps

`Orbital.Atlas.MeasuredRows` specifies the geometric inputs used to
construct the group chart and the mixed orbital evaluations of
`AubertComparisonsStatement` at one component. The table is the row
normalization of a single atlas. The hypotheses give a measured ordered
entry at the selected embedding, central and torus measures, class lists
and the orbit identifications of `AubertProductOrbits`.

`Side.atPoint` transports a point from a factor group to the group at
its packet key. `Side.atKey_atPoint` verifies directly that evaluation of
the transported connected test gives the original value. Applied twice,
this gives `Atlas.target_apply`, which describes the ordered test as the
positive test times the negative test on `productPoints`.

`MeasuredRows.chart` uses `AubertOrderedAtlas` for the embedding equation
with the tensor correction. Its two test conditions follow from the source
orbit map on the specified coset and the diagonal product of quotients.
The source twisting character is trivial by the definition of the atlas
datum. `MeasuredRows.evaluations` uses `ProductRows.mixed` on the same
target test to get all mixed entries of the grid, with a single point and
scalar per pair of indices independent of the test. `MeasuredRows.charts`
packages both results in the existential form of the comparison statement.

These constructions require the measured orbit identifications, including
those for the mixed pairs. They concern the group chart and do not supply
the Levi charts or descent conditions.
