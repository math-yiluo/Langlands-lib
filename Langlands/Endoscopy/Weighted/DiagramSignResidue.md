# Residue action of a root reversal

`Symmetric.signResidue` is the residue action of the sign involution of
[a symmetric diagram root](DiagramChi.md). For the unramified choice
of characters in Mœglin–Waldspurger I.6.3, p. 164, we need to determine
where a unit can fail to be a norm. The norm character here is the one
used for symmetric orbits in Kottwitz–Shelstad, *On splitting invariants
and sign conventions in endoscopic transfer*, §3.4, p. 7.

`RootCharacter.inertia_iff_lift` applies to a finite extension of a
nonarchimedean local field embedded in its separable closure and an
automorphism admitting a Galois lift. It acts trivially on residues if
and only if one can take this lift in inertia. Indeed the embedding
preserves the spectral norm, so equality of reductions is detected
upstairs. If the lift fixes the residues of the embedded field, its
residue action comes from an element fixing that field pointwise by
[`map_residueHom_fixingSubgroup`](../../Galois/Local/SeparableUnramifiedGaloisProof.md).
Right multiplication by the inverse of that element gives an inertia lift.

For a finite normal splitting field inside the separable closure,
`Symmetric.signResidue_eq_one` identifies triviality of this action
with inertia symmetry. A lift inducing the required automorphism on
the root field still reverses the root, since the fixing subgroup of
the root field is the root stabilizer. Conversely any inertia reversal
induces that same involution by independence of the reversing element.

In characteristic zero with the spectral norm on the splitting field
and odd residue characteristic, `NormCharacters.fixed_unit_norm` now
applies the [unit norm calculation](RootNorm.md) wherever inertia
does not reverse the root. Given the norm characters, `ramifiedData_of_signs`
therefore verifies the [ramified product conditions](DiagramRamifiedRoots.md)
for any of their specified extensions from the sign rules for the group
and active Lie denominators.
