# Adapted cocharacters in the common grade

This is the passage from the finite-field raising property of Waldspurger,
*Endoscopie et changement de caractéristique*, §§2.9–2.10, to root coordinates
in a fixed apartment. A single cocharacter must work for the two realizations
of the same grade. The embeddings and the group action here are those of
`Residual.Grading` from `FacetGrading`.

`Grading.Split` asks for a maximal split torus in the identity component of
the fixed group. For each of its cocharacters it requires an integral linear
functional on the common character lattice, invariant under transport, which
identifies two subspaces at every depth. Weight two must correspond to
`Transport.weightTwo` and weights at least three to `Transport.higher`.
These conditions encode the root space calculation for the torus in a split
apartment. In particular nonzero weights exclude the toral summand.

`Residual.Raises` says that some conjugate by the common finite group has
weight two for a direction fixed on the relevant roots. Adding any vector of
higher weights to this conjugate stays in the same orbit. These are exactly
the two conditions on the vector and its translate used for a nearby facet.

`Grading.Split.raises` assumes `GradedNilpotentRaisingStatement`, the prime
and rank bounds, the split torus comparison, and nilpotence in the ambient
finite-field Lie algebra. For a nonzero vector, the support condition gives
an integral index after multiplication by the grading order. Apply the
finite-field statement in that grade, then map both conjugators through
`Grading.connected`. Invariance on all characters implies invariance on roots
by `Transport.root`. The two subspace identifications give weight two and
put each higher-weight correction in the intersection to which raising
applies. Equivariance, additivity and injectivity pull the resulting equality
back to the common grade. The separate lemma `raises_zero` uses the zero
direction, whose higher subspace is zero, so this case needs no integral
index.
