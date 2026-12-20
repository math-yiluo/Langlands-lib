# Construction of the connected comparison

`Langlands.Endoscopy.Generic.tableComparison` proves
`TableComparisonStatement`. It is `tableComparison_of_inputs` applied to
`tableCoordinates` (module `TableCoordinatesProof`), to `germSymmetry`
(module `GermSymmetryProof`) at the two universe levels of the source and
of the product, to `germTest` (module `GermTestProof`) and to
`classicalComparison` (module `ClassicalComparisonProof`), all in
`Langlands.Endoscopy.Generic`.

`tableComparison_of_inputs` uses the witness of a table key for each of
the three charts. Substitution of the parameter at that key permits
application of `TableCoordinatesStatement`. The test map returned there is
exactly zero extension after transport, giving `TableChart.Realizes` in
each case. Apply the hypothesis on these coordinates to obtain the two
character germs.

Use `GermTestStatement` with the given Haar measures, taking the product
on the two factors. This gives two contracting chart families and their
realization. `GermSymmetryStatement` supplies the actions on the Lie
algebra tests, once on the source and twice on the product. Each acts on
the very charts just obtained, so the three compatibility conditions hold
simultaneously. The resulting regular test uses the original field, and
`ClassicalComparisonStatement` with the identity field isomorphism now
gives the desired comparison.
