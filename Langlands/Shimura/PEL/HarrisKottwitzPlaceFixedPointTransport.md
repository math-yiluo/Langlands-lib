# Transport of place-model fixed-point sums

`placeModelFixedPointSum_transportCorrespondenceCoefficient` proves that an
isomorphism of coefficient diagrams on a number-field trait preserves the
place-model fixed-point sum when the correspondence coefficient is transported
through the isomorphism.

The transport is intertwined by the isomorphism on the two legs of the
correspondence. Applying `correspondenceCoefficient_intertwine` to the
closed-fibre squares preserves this identity. The closed-fibre isomorphism
then gives equality of the geometric sums by
`fixedPointSum_eq_of_modelCoefficientIso`.
