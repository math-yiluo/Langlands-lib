# Adjusting the central character of an arbitrary local lift

The character relation of Zou, *Local metaplectic correspondence and
applications* (2023), §3.1, (3.2), tests only lifts of powers. Remark 3.1
explains the relevance of the scalar power relation. Here
`IsKPCharacterLiftWithCentre` combines `IsKPCharacterLift` and the prescribed
scalar action on the full covered centre for the same representation.

## Changing the central action

`IsKPCharacterLift.adjustCentre` extends the argument of
[`KPChangeLiftCentralCharacter`](KPChangeLiftCentralCharacter.md) to a
character lift without any hypothesis of essential square integrability.
Let $\omega$ be the central character of the lift and $\Omega$ the desired
one. Suppose they agree on the coefficient group and on the lifted scalar
powers. The theorem assumes the diagonal torus law, skew symmetry of the
pairing and identification of its radical with the subgroup of powers.

A central element with determinant an $n$-th power is a product of an
element of the coefficient group and a scalar power lift. Thus
$\Omega/\omega$ is trivial on the central intersection with the one-block
power subgroup. The [extension lemma](AmbientCentralCharacterTwist.md)
gives a smooth character of the cover restricting to this quotient and
trivial on the preimage of the determinant-power subgroup. Twisting by it
changes the central action to $\Omega$ and preserves the character identity
by `IsKPCharacterLift.twist_of_determinantPower`. The theorem returns the
twisting character together with these properties.

## Recovering the agreement

`IsKPCharacterLift.withCentre_of_support` starts with an arbitrary character
lift for the twisted Steinberg cover with Hilbert pairing or its inverse.
The desired character must agree with the given coefficient character and
recover the ordinary scalar character on scalar powers. Irreducibility
gives a central character for the original lift. Under the assumptions
`KPGoodRegularSupportStatement` and `KPCharacterLocalIntegrabilityStatement`,
[`scalarPower_of_support`](KPFixedCentreScalarPower.md) proves agreement
on scalar powers. Applying the twist produces a lift on the same vector
space with the required full central character. The ordinary representation
stays fixed.
