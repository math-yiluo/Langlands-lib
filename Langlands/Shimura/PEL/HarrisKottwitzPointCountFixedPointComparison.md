# The place-model form of the point-count fixed-point sum

`TraitClosedLeg` records a closed-fibre leg commuting with the given
trait-level map and its geometric special-fibre map.
`traitFixedPointSumFromClosedLegs` uses both squares to restrict the
coefficient map and form the Frobenius-twisted sum.

`traitFixedPointSum_eq_placeModelFixedPointSum` compares two presentations
of the same model correspondence over the trait at \(v\). The closed-fibre
map obtained from `Over.pullback` agrees with `placeClosedFibreMap` by the
universal property of the pullback. The geometric legs and Frobenius are
the same in both presentations. Equality of the two closed legs then
identifies the coefficient maps after the successive restrictions to the
closed and geometric fibres, so the local trace sums agree.

`placeModelFixedPointSum_nsmul` proves the effect of multiplying the
coefficient map by a natural number when the geometric fixed-point set is
finite. Both restrictions preserve the multiple, and the trace and finite
sum multiply by it as well.
