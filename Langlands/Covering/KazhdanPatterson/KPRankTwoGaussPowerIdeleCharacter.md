# The character of the power ideles for the rank-two Gauss sum series

Kazhdan and Patterson use a character on the product of the local power
groups of the modulus in §II.3 of *Metaplectic forms*, pp. 130–131.
This module derives its adelic power-group form from the Hecke extension of
that character.

The map `powerIdeleLocalComponents` reads the components of a power idele at
the finite places in the modulus and at infinity. It is continuous in the
subspace topology. The Hecke extension on \(S\)-integral ideles factors
through these local powers. An idele whose \(n\)-th power is \(S\)-integral
is itself \(S\)-integral, since the valuation groups have no nontrivial
\(n\)-torsion for \(n>0\). The Hecke extension therefore kills the kernel
of the power map and descends to `powerIdeleCharacter`. The local formula
makes the descended character continuous on the open \(S\)-integral subgroup
of the power group, which implies continuity everywhere.

For `powerIdeleCharacter_of_principal`, take an adelic \(n\)-th root of the
given principal idele. Since the ring of \(S\)-integers is principal, the
root becomes \(S\)-integral after dividing by a principal idele. Raising
this new root to the \(n\)-th power gives the diagonal idele of an \(S\)-unit
that is a local \(n\)-th power at each place of the modulus. The local
character is trivial on this unit by the defining condition of
`KPGaussSeriesCharacter`. The removed principal factor contributes \(1\)
by the Hecke character property.

[Kazhdan and Patterson, *Metaplectic forms*, §II.3.](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
