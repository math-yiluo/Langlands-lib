# The ordinary torus inside rigid duality

The pair $[1\to S]$ in the torus category of Kaletha, *Global rigid inner
forms and multiplicities of discrete automorphic representations*, §3.7,
Theorem 3.7.3, has quotient $S$ with quotient map the identity. `ordinaryPair`
uses the unit of the group scheme for the inclusion. Its source is the
trivial group scheme, whose structure map is the identity. The inclusion
is monic because its source is terminal in the slice. Over every
algebraically closed extension the image is the trivial point subgroup
and the quotient acts as the identity on points (`ordinaryPair_valid`).
The completed pair still has trivial point subgroup since its quotient
map is the base change of the identity.

`ordinaryToRigid_id` shows that the upper left arrow of the first diagram
acts as the identity for this pair. Indeed, the lattice map of the identity
is the identity, and so is its induced map on torsion classes.

The augmentation relations for the identity quotient generate exactly the
kernel of the projection to coinvariants. The resulting `ordinaryPlusEquiv`
identifies the local rigid lattice group with the torsion subgroup of the
ordinary coinvariants, preserving classes of cocharacters.
`ordinaryLatticeLocalization` composes [torus localization](TorusCompletion.md)
with this identification for the completed identity map. Its values vanish
outside a finite set since the rigid localizations do.
