# Comparing conductor units with sections of the unit quotient

This is a local step in the proof of `NormalizationKernelStatement`.
`Displays` relates a unit of the upper conductor algebra to a global
section of the sheaf cokernel of the map on units. A pair of lifts of
the unit and its inverse has product descending to a function $c$ with
residue one. The first lift gives a unit on the preimage of $D(c)$.
The relation requires this unit to project to the given section there.

`Patch.complementary` covers the rest of the scheme by isomorphism
opens, using `Patch.iso_of_zero` on $D(1-c)$. On each of these opens
the quotient vanishes by local lifting. Sheaf gluing and separatedness
therefore give existence of a displayed section for every unit and
uniqueness from its value on $D(c)$. Multiplication works by restricting
both representatives to the intersection. Swapping the lifts gives
negation, since their product comes from the base.

`Patch.zero_iff` identifies the kernel. If the class vanishes, the
representative descends as a unit by `NormalizationUnits.lift_ratio`.
`Patch.descend` then puts the residue in the lower algebra. Applying
the same reasoning to the inverse gives two lower elements whose
product differs from one by a nilpotent, using the auxiliary ideal of
`Reduces`. Thus the first is a unit. Conversely, when the conductor
unit comes from a lower unit, both lifts descend by residue detection.
Their product is invertible on $D(c)$, so the local class vanishes.
Applying the kernel criterion to a difference gives `Patch.eq_iff`.
