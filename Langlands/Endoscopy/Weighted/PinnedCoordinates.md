# Levi coordinates of a pinned integral model

`Unramified.PinnedLevi.coordinates` realizes `LeviCoordinates` at a
compatible diagram origin. It links the compact decomposition of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.2,
pp. 141–142, to the choice of Levi representatives in §5.4, pp. 153–154.

`PinnedLevi` specifies the rational Levi subgroup as the image of the
integral model's generic fibre in the chosen ambient chart. It fixes a
point of the twisted Levi over the ambient origin, compatibility with
left translation, the compact subgroup and integral model, the action
of the pinning, the coroot correction condition and centralization by
the split subgroup. `originChart` is the associated compact origin for
a finite pinned field. `position` gives the ambient position and
exponential decomposition by `TwistChart.pinned_position`.

The closed immersion induces an embedding on rational points. Restriction
to the specified image therefore gives the topological group isomorphism
`group`. `intersection` computes the preimage of the compact subgroup by
the level condition of the twisted Levi model. `extend` applies the
inverse isomorphism and extends scalars to the separable closure. Its
continuity follows from the homeomorphism onto Galois fixed points.

`Compatible` requires that the corrected origin induce the integral
Levi action, that the correcting point have the prescribed image and
that the rational locus be the translate of the rational subgroup.
`geometric` extends scalars in left coordinates based at the chosen
point. To obtain right equivariance, `intertwines` first identifies the
adjoint action at that point by applying the injective inclusion into
the ambient space and using conjugation equivariance. Naturality of
extension of points then identifies it with the action at the corrected
origin. `PinnedField.common_power` supplies the positive exponent and
the common rational power needed for `coordinates`. Finally `rational`
applies the coset criterion to the geometric image of every Levi point.
