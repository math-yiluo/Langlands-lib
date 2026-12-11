# Cartan data in the exponential chart

The exponential of a compact Cartan subalgebra gives the slice used to evaluate a locally conjugation-invariant function. The tangent at zero is the inclusion of the Cartan in the ambient real Lie algebra. Its complexification is `cartanSliceEquiv` followed by the inclusion of `cartanSliceSubalgebra`.

`nonempty_compactCartanSliceBasis` transports the ordered adjoint weight basis from `CompactCartanInfinitesimalCharacter` through `expChartLieEquiv`. The real Cartan labels record the restriction of each complex weight to the Cartan. Multiplication by `−i` in `cartanSliceChamber` makes the ordering equal to the ordering by imaginary part at the real chamber vector. The resulting subalgebra is split Cartan by `splitCartanOfReductive` and invariance under Lie equivalence.

These identifications supply the coordinates for `rightEnvelopingEvaluation_center_of_cartanExpansion`. They follow from the exponential chart derivative and scalar extension of the Cartan inclusion.
