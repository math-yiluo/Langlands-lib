# Obtaining the unitary expansion

Apply `classicalPatch` to the given exponential chart. Its rescaling of
the group measure is right invariant by `unitaryAction`. For the chosen
additive character and pairing scale, `unitaryFiltration` supplies the
lower shift, a lattice and a sequence of powers tending to zero.

The unitary part of `classicalGerms` supplies an initial quotient orbital
distribution at the shift. Both the filtration and the local orbit
calculation use the commutator with this point, so their linear maps
agree by extensionality. Apply the orbit calculation with the filtration
lattice and the given centralizer coordinates. It gives a normalized
orbit term, the frame mass formula and an orbit patch. The annihilator
of the lattice is compact and open by self-duality. Using it in the
patch with the filtration's lattice equality gives `WhittakerLattices`
for the normalized orbital integral.

Now use this quotient orbital integral for the prescribed regular term
in `classicalGerms`. The shift has all simple subdiagonal entries equal
to one. For each family member, `UnitaryRegular.unitaryHowe` supplies
the local bounds for its Fourier distribution using irreducibility and
the invariant pairing. Insert the resulting coefficients in the germ.
The equalities of the distinguished point, distribution and dimension
transport the lattices to that germ. The last implication of
`classicalGerms` then gives the support exclusions and the coefficient
formula under individual multiplicity one.
