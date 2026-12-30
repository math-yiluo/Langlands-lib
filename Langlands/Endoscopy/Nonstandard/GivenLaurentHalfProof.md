# Realizing one supplied family on the Laurent disc

`givenLaurentHalf` proves `GivenLaurentHalfStatement` in
`GivenLaurentFamilies`. It combines the geometric characteristic calculation
of `LaurentPinnedProof` with the comparison of the ambient integral for the
given family.

After identifying the Levi subset with the full set, use the Weyl order
part of `GroupGoodAt` and unramifiedness in `givenLaurentFrame`. The frame
identifies the given integral model with the twist of a pinned split group.
The based root datum isomorphism transports the Coxeter bound, giving good
characteristic for that pinning. Choose relative Lie schemes and the
differential of the model isomorphism. Chevalley restriction and the Kostant
section give a pinned pair by `ToralTwist.pinnedPairOfLift`. Precompose its
characteristic map with the inverse differential to obtain the map for the
given model.

Apply this map to the generic point associated to the ambient image of the
base vector. The restricted orbit equality in the chart gives the original
toral orbit by injectivity of restriction on orbits. For the geometric
characteristic, compose the chart transporter with the given Levi embedding.
Naturality of the differential with respect to scalar extension and the
adjoint action gives the conjugacy in the ambient group. Evaluating the chart
tangent on the weights of inverse-restricted characters gives the required
coordinates. Thus `LaurentFrame.characteristic` identifies the geometric
characteristic with the quotient of the chart lift. `laurentExtension` gives
an integral section with this regular generic characteristic.

`laurentCameral` supplies the cameral torus, a chart over the same lift and
the character-compatible isomorphism from the given chart torus. Apply
`ambientUnitSection` with this isomorphism and the full-row instance of
`Uses`. It supplies the section stabilizer, finite class set, transported Haar
measure and ordinary unit integral identity. The chosen pinned pair provides
the descent equation for the orbit since the differential cancels its
inverse. Finally `fullLeviUnitSum` expresses the stable value as the ordinary
sum times the half discriminant. Substitution gives the stated value in terms
of the pinned orbit.
