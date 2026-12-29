# Stable support geometry with shifted local pullback

`PerverseAction.HasStableColumnAction` is a condition on a derived cap map and an alternating pairing for the geometric total complex. The action must commute with the lifts of the component operators. `HasAmbientCapFibers` asks for the radical quotient and product comparison at all points of the open and for the shifted boundary test on simple retracts of the total perverse cohomology. At a point $x$ with $\dim\overline{\{x\}}=z$ the test shifts by $-z$. The simple column tests, including their weight comparisons, are required on strictly nested supports of the corrected stable summands realizing the trivial character.

`PerverseAction.hasStableSupportGeometry_of_shiftedCaps` gives `HasStableSupportGeometry` under this condition and the following inputs.

* A proper model with smooth source over a finite field, dimension bounds, filtered perverse cohomology and split geometric perverse degrees, with the geometric total a retract of its geometric direct image.
* An irreducible geometric base, a flat map to the defect chart, the good open condition, defect loci, invariance under field extension and neutral ranks realizing the pairing over the open.
* Equivariant reflection, lifts realizing both the perverse and top actions, and the orbit trace on the fibres.
* The proper ceiling, splitting, support geometry, strict local cap, cap row, filtration and stalk product action statements.

For any corrected stable retract, a further simple retract in a perverse degree is still a retract in that degree of the total. Thus the same local charts work by `HasShiftedCapChart.retract`. The closure of the generic point is the chosen support, so its dimension provides the shift in `HasAmbientCapFibers.shifted`. The proper splitting supplies the vanishing used to pass from the simple column tests to weighted generic columns. The polynomial defining the corrected projector commutes with the cap map. Apply `HasWeightedGenericColumns.shiftedPointed` and then the cap filtration reduction `hasStableSupportGeometry_of_caps`.

This is a conditional reduction of the stable support argument in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.7–7.8. The local tests on the total and the use of two generic points are internal sufficient conditions. The existence of models with these properties is a separate geometric question.
