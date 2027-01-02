# Translating measured Levi representatives

In `PrincipalCuts`, fix a local group $M$, an automorphism $\tau$ and a
measured twisted orbit $x$. The operation `Orbit.translate x a` for
$a\in Z(M)$ multiplies its representative on the left by $a$. It retains
the discriminant and the measured quotient of the whole twisted centralizer.
No fixedness under $\tau$ is needed. Indeed, centrality cancels $a$ from
both sides of the twisted centralizer equation.

This is an internal construction from `LocalPrincipalFamilyProof`. Applying
its inverse shift construction to $a^{-1}$ gives the desired data.
`shift_translate` records `Shift` and `translate_unique` identifies any
other realization by uniqueness of the shift. Heterogeneous equality of
the orbit measures becomes equality after identifying the two centralizers.
In particular `translate_compact_volume` preserves the Haar volume of the
compact part intersected with the preimage of any fixed subset of the
ambient Levi, allowing restriction to the connected part in a component
calculation. `Descent.inChamber_of_translate` uses this translate as the
witness in `InChamber` given a chamber point, an ambient correspondence,
and an extension for the translate.

## Discriminants of the measured rows

`PacketTable.Orbital.Datum.central_discriminant` uses the adjoint identity
for a central multiplier from `LeviSeparationReduction`. Every power is
central and leaves the twisted adjoint differential unchanged.
`Discriminants.translated` starts with the equalities in `OrderedCoefficients`
for a source list and two ordered target lists. It identifies their translated
multipliers with the algebraic square root discriminants at rational
conjugates of the corresponding central norm translates. On the source it
uses the source multiplier. On the target it uses the **product** of the two
multipliers and projects the translated point before taking its conjugate.
This follows by invariance under conjugation, the preceding adjoint identity
on the source and on the projected target, and preservation of orbit
multipliers. The three local central shifts can be arbitrary in this
numerical identity. Identifying their representatives with the algebraic
translates is a separate compatibility condition.
