# Images of paired transporters under chart restrictions

`pairedTransportersRestrict` proves `PairedTransportersRestrictStatement`.
The calculation uses the restriction of charts over each field separately.
The two results combine because the same list of subsystem roots is mapped
by the same inclusion, with the same scalar witnesses as before.

## Passing to the pinned coordinates

Write $M$ for the smaller chart, $C$ for the ambient chart and $j$ for the
inclusion. Both character lattices have labels in $D.X$. `torusIso` identifies
the pinned tori by those labels. The root labels agree on the subsystem by
`LeviCoordinates.root`. The coroot labels agree because the pairings against
each character agree by `LeviCoordinates.pairing` and the split torus pairing
is perfect.

`torusIso_square` checks the two maps from the ambient chart torus into the
ambient group on points over the separable closure. This suffices by
`IsSplitTorus.hom_ext_kpoints` since the field is infinite and the target is
affine. The point supplied by `Chart.Restricts.torus` is the image under
the torus isomorphism, as can be checked on every character.

This gives a `Chart.Placement` with the smaller chart's own pinning and
conjugator. Its `pinnedMap` is $j$ after changing both frames. The equation
`pinnedMap_raw` follows from `Chart.Restricts.map_root` by undoing the
ambient frame change. `pinnedMap_point` gives the corresponding identity
for group elements by cancellation of the two ambient conjugations.

## Lifts and words

`map_isRootLift` composes both additive root homomorphisms with the pinned
map. On each test scheme, the torus square transports equivariance and the
rank-one relation using the equalities of roots and coroots. The differential
carries the normalized tangent to the ambient one by `pinnedMap_raw`, so
the normalizing scalar is unchanged. Applying `pinnedMap_point` to the
three-factor word gives the claimed lift.

The rational map $j$ commutes with the Galois action. Thus it preserves
fixedness under the subgroup fixing the tame field and takes each
coboundary to the coboundary of the image. `Chart.Restricts.exists_lift`
gives the ambient torus point with all character values unchanged.
`imageLifts` uses the images of the lift family on the subsystem and the
identity elsewhere. Induction on the list shows that its product on the
included word is the image of the original product. The scalar and
character witnesses therefore give exactly the required graded comparisons.
This argument uses neither the prime bound nor the rank bound.
