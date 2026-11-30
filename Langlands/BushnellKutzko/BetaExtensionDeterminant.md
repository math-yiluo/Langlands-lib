# Relative determinants on the intertwining intersection

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, Annals of Mathematics Studies 129 (1993), (1.2.2)–(1.2.4), printed
p. 25 (PDF p. 37), and the determinant condition of (5.2.2)(ii), printed
pp. 166, 175 (PDF pp. 178, 187). The retained source
`bushnell-kutzko-1993-admissible-dual-gln` has SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.

`exists_integerUnit_relative_det` takes a relative automorphism in the
level-zero unit subgroup of the base lattice chain. Its action and inverse
action preserve the relative chain and both determinants are integral, by
computing the determinant in an extension of an integral lattice basis.
They are inverse to one another, giving a unit of `subfieldIntegers F E`.

`BetaExtensionDeterminantCondition` spells out the residue determinant
condition on a character of `J` in `BetaExtensionStatement`.
`relativeUnit_character_intertwines_of_det` proves that this condition
gives a character on `U(𝔅_β)` intertwined by all centralizer units.
On the relative unit intersection, lift the conjugating element and the
tested unit to `Aut_E(V)`. The relative determinants of the tested unit
and its conjugate are equal, so the same integral unit computes both
residue values.

`determinantCondition_of_centralizerIntertwining` proves the forward
implication using the residue determinant criterion on the relative chain.
Restriction of scalars carries its filtered units to the corresponding
relative units of the base chain. The relative units at depth one lie in
`J^1` by the centralizer summand of the defining lattice, so the restricted
character is trivial there. The centralizer intertwining hypothesis
supplies full intertwining on the relative chain. The integer-ring
isomorphism from the integral closure to the spectral valuation ring
transports the resulting residue character to the field in the
classification statement.
