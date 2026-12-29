# Stable charts from cap actions on proper models

This is a conditional reduction for the good open in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Theorem 7.8.3 and §§8.8.3–8.8.7. It relates the inputs for [shifted cap tests](ShiftedStableCaps.md) to the two complexes in the [transverse comparison](ChartProduct.md).

`PerverseAction.HasCapModel` asks for a proper morphism with smooth source, fibre dimension bound $d$, geometric base dimension $s$, filtered perverse cohomology and a geometric splitting. The geometric total is a retract of the resulting geometric direct image. It carries the following additional structure.

* `PerverseAction.HasCapOperators` uses the same lifts of the group operators for the perverse actions and the ordinary action in degree $2d$. On that ordinary sheaf there is a global trace with a generating orbit on each geometric fibre.
* A degree-two operator has [Lefschetz powers](CapSymmetry.md) about $s+d$. The lifts commute with this operator on perverse cohomology.
* The cap map commutes with the lifts on the complex. The pairing, ambient fibre tests and simple column tests on corrected stable summands are those of `HasStableColumnAction`. A flat map to a defect chart and [good cap ranks](GoodPicardRanks.md) relate the pairing to the defect over the open.

`PerverseAction.HasCapModel.geometry` extracts the defect function and good open, builds equivariant reflection and applies `hasStableSupportGeometry_of_shiftedCaps`. This uses the proper ceiling, support splitting, support geometry, strict local cap, cap row, filtration and stalk product action statements.

`HasStableCapChart` identifies a given family on the open with the restricted geometric pullback of an arithmetic stable grading on an irreducible geometric base carrying such a model. `HasStableCapChart.stable` uses this identification to obtain the invariant embeddings of [the stable chart test](StableChart.md).

`HasTransverseCapCharts.charts` applies the test separately to the two graded families on every member of the support cover. The dense range, ordinary lisse cohomology and transverse torsor hypotheses then give `HasTransverseCapCharts.comparison` via `TransverseCharts.comparison` with character averaging, character symmetry and the stable support meeting statement as inputs. The conclusion is graded comparison on the arithmetic base. The construction of the geometric models and the verification of those support statements remain hypotheses.
