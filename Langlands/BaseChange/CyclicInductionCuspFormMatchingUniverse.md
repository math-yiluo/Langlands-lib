# Universe transport for cyclic induction cusp-form matching

`CyclicInductionCuspFormMatchingUniverseStatement` changes the upper field
and upper representation universes in
`CyclicInductionSupercuspidalCuspFormMatchingStatement` with the lower field
universe fixed. The matching premise comes from Henniart–Herb, §7.7.

The proof realizes the upper field as a finite extension of `Padic p` and
chooses a model in the desired universe. The algebra equivalence over the
lower field is bicontinuous because the given topology and the canonical
p-adic topology agree. It preserves the norm subgroup and carries the
basis, cyclic generator and sign eigenvector to the model.

On the upper general linear group, the finite-dimensional fixed spaces of
an admissible representation along a countable neighbourhood basis give
an equivalent small realization. The isomorphism preserves irreducibility,
supercuspidality and inequivalence to all the nonidentity cyclic conjugates.
Apply cusp-form matching to this realization using the pushforward of the
supplied upper Haar measure. Pull back the upper test, carrying its
vanishing constant terms and the matching relation back to the original
field. Change of variables and the representation equivalence identify the
ordinary character and each conjugate character on the pulled-back test.
They retain the same nonzero value.
