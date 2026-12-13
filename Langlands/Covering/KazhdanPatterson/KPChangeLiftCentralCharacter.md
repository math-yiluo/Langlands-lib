# Changing the compatible central character of a metaplectic lift

Consider a determinant-twisted cover $G$ of $\mathrm{GL}_r(F)$ over a
nonarchimedean local field, of positive rank and with $n$ nonzero in the
field. Assume its diagonal cocycle is `torusPairing H c`, with $H$ skew and
left radical $(F^\times)^n$. Let $\widetilde\omega$ be a character of the
centre restricting to the chosen faithful coefficient character.

`KPChangeLiftCentralCharacterStatement` starts with a genuine smooth
representation satisfying `IsKPCharacterLift` for a given linear representation,
essentially square-integrable modulo the centre for every quotient Haar measure.
Suppose its action on each scalar power lift $s(a^n I)$ agrees with
$\widetilde\omega$. Then there exists a genuine irreducible lift of the same
linear representation with the same essential square-integrability property
and with central action $\widetilde\omega$ on the entire centre.

## Proof

The argument combines the extension result of `AmbientCentralCharacterTwist`
with transport of character values under twisting. Obtain the original central
character $\omega_0$ by `exists_centralCharacter_of_irreducible_localCover`.
On the intersection of the centre with the determinant-power preimage,
`exists_scalar_power_of_mem_center_of_det` expresses the projection as a scalar
$n$-th power. The element itself factors as a coefficient times a scalar power
lift. Both factors act as prescribed, so comparison on a nonzero vector shows
that $\widetilde\omega/\omega_0$ is trivial there.

Apply `exists_smoothCharacter_extend_center_of_powerLevi` with a single block.
It extends this quotient to a smooth character $\chi$ of the cover trivial on
the determinant-power preimage. Twisting by $\chi$ gives the required central
action. `essentiallySquareIntegrableModuloCenter_twist` divides the original
witnessing character by $\chi$, recovering the same square-integrable twist.

`IsKPCharacterLift.twist_of_determinantPower` preserves the lift identity.
Irreducibility and admissibility are invariant under smooth character twists.
Both coefficients and corrected star elements are in the determinant-power
preimage, the latter because the star of $x$ projects to $x^n$. Thus genuineness
is preserved and `JacquetLanglands.HasCharacterValue.twist` leaves all the
cover character values in the identity unchanged.
