# Measurability of the intrinsic elliptic scalar

`regularSlice` pulls the zero extension `regularEntry` back along the negative coset parametrization of a real rotation model. If the weight of the distinguished pair is zero, `measurable_regularSlice` proves that this scalar is measurable. More generally, `measurable_regularEntry_comp` applies to every continuous map to the full group when the full group is Hausdorff and σ-compact and open sets in the domain are measurable.

The proof uses `regularChartSet_eq_range` and `regularEntry_eq` to descend a continuous formula through a parametrization. No measurability assumption on `selectedCoordinates` is needed.

* In simple compact coordinates each signed pullback is continuous, as are the torus character and the denominator product. `product_pull_ne_zero` permits division. The finite sum selected by a fixed sign assignment is therefore continuous on this open part of the torus.
* Fix signs admitting a chart. In the parametrization by a full group conjugator and simple coordinates, `regularEntry_parametrize` identifies the pulled back value with this continuous sum. For a closed subset of the complex plane its preimage in the parameter space is closed and hence σ-compact. The continuous image is exactly the intersection of the preimage in the group with the signed chart locus.
* Union over the finitely many choices of signs. The resulting σ-compact set pulls back to a countable union of closed sets. If the target set contains zero one must also include the complement of the chart locus. This complement pulls back to a measurable set by the same σ-compactness argument for the locus itself.

The proof concerns measurability. It supplies no bound on the size of the quotient near singular elements and leaves local integrability separate.
