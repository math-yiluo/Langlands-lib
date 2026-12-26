# Geometric enlargement by ordinary local units

Let `V ⊆ W` be finite sets of places of a number field, with all infinite
places in `V`. Let `Lv` be the transfer levels of a global K-group `G`
and `ζ` a character of a global central torus `Z` in `G`. Assume that every
finite place of `W` outside `V` is good for `Lv.tests ζ`.

`RealizedTests.enlarge` acts on functions on `Z.Domain V`. Given a point
of `Z.Domain W`, take its restrictions to `V` and to the added places.
Evaluate the function at the first restriction, using zero if that
restriction is outside `Z.Domain V`. Multiply by the product of the local
units at the second restriction. This definition uses exactly the
pointwise rule of `GlobalCentralTorus.UnramifiedProduct.tensor_apply`.
In fact `enlarge_eq_tensor` proves equality with the function underlying
`P.tensor f u` for any such product `P`, any old test `f` and any test
`u` of `P.tests` whose values are the indicated product of units. This
comparison assumes that `u` is available in the specified extra test space.

`geometric_transition` proves that this operation gives the geometric
realization of the tensor extended by `RestrictedTensor.transition`.
The proof works on functions before imposing any smoothness or support
conditions on the realized tensors. Thus the same equality applies to
the underlying functions of `toHecke` whenever that map is defined.

## Evaluation and normalization

`LocalLabels.unitAt` evaluates the prescribed unit on one finite
component. It contributes one at an infinite place. `LocalLabels.units`
multiplies these values. `LocalLabels.points_transition` first compares
evaluations on all points, for any labels and without a goodness
assumption. On an elementary tensor `prod_blocks` and `prod_places`
separate the joint infinite factor. The remaining product splits over
`V` and its complement in `W`. The definition of `RestrictedTensor.extend`
keeps each old block and puts the unit on each new one. Linearity gives
the identity on arbitrary tensors.

For `LocalLabels.ofLevels`, `units_value` computes the product on a set
`S` of good finite places. At a tuple `k * Z.embedAt S j z` with each
coordinate of `k` in its compact level, it is the inverse of
`ζ.onPlaces S z` in the complex numbers. This follows by multiplying
`LocalTestData.unit_value` for `PlaceTests.unit_spec` over `S`. In
particular the product is one on the compact levels themselves.

## Why extension by zero works

`height_units` considers a global index `i` and a point on its tuple of
local components over `S`. If the unit product is nonzero, `unit_spec`
gives a central multiplier at each place moving the point into the
compact level. The local height there is trivial. Indeed,
`characterNorm_ofPlace` expresses the norm of a rational character on a
local insertion as its local norm, which is one on the compact image of
the level under `toPlacePoints`. The central multiplier has height in
`Z.heightImage i` by `centralHeight`. Cancellation puts the original
height in that same subgroup. This argument does not need a unique global
lift of the indices on `S`.

For `restrict_mem_of_units` choose a global index lifting the tuple on
`W`. The product defining its height splits over `V` and the added set.
When the added unit is nonzero, cancellation in `Z.heightImage i` leaves
the smaller height in this subgroup. The infinite places in `V` and `W`
allow `domain_indices_explicit` on both sets. Thus the smaller restriction
is in the domain. If the unit vanishes, both sides of the enlargement
identity vanish regardless of the smaller height.

## Auxiliary group

The target is realized by zero extension from the tuple of designated
components. A newly added finite place has a unique local index by
`LocalLabels.finiteIndex_eq`, and the infinite block is unchanged.
`TargetLevels.geometric_transition` proves the formula for the target of
`TransferSetup` when the added places are good for `T.target`. The proof
uses `geometric_toLevels`, `RealizedLevels.Target.toLevels_transition`
and `RealizedLevels.Target.good_iff` to apply the formula with the
auxiliary group, its transfer levels and its own central character.
