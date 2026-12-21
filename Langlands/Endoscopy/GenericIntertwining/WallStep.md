# A maximal step from one inner operator

This is an application of induction by stages to a signed step of the reduction in AGIKMS v3, §§2.1–2.3. `WallData.ChosenLift` records a representative in both the compact model and the wall Levi carrying the target in the common frame to the actual endpoint on the torus. `fromClass` obtains it from any relative Weyl class fixing the boundary cocharacter, using a representative in the level. The source of the step is the intermediate chamber of the signed move.

`ChosenLift.step` takes a scalar entry chart for the crossing label, a smooth inducing representation, an inner operator and its integral formula at the identity. The inner radical has the measure transported from the product of scalar measures in the entry chart. For the Whittaker comparison one supplies the two outer Jacquet formulas on a common cell and the inner coefficient identity for all inner sections.

The intersection of the level with the wall Levi is compact by closedness of the Levi. The chosen representative belongs to that intersection. The transported full radical comparison and `FullRadical.realizes_induce_iff` now give the ambient integral for the induced operator with the quotient measure. Closed complement descent and change of variables through the entry parametrization give `EntryChart.Integrates` at every point. With the same operator and measure, `FullRadical.reduces` gives the singleton reduction and hence `MaximalInput` for the signed chain. Thus the product calculation and the maximal comparison use the very same induced operator.

This application does not establish the entry parametrization, the two outer Jacquet formulas or the inner maximal coefficient identity.
