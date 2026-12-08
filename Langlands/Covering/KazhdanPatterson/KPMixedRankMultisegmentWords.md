# Recognition of Zelevinsky words at arbitrary cuspidal ranks

`KPGenuineSmoothRep.HasCommonIrreducibleSubrepresentation P P'` means that
there is a genuine irreducible representation with embeddings into both
`P` and `P'`. This predicate expresses the common socle hypothesis used
to compare two products at their given central characters.

`exists_refinedJacquetConjugate_of_common_subrepresentation` uses embeddings
of both products into inductions of irreducible quasicuspidal Levi data.
The common irreducible subrepresentation and these embeddings give a
nonzero map from the second product to the first cuspidal induction.
When the second product is isomorphic to the normalized induction of an
irreducible genuine representation `A` on a coarse covered Levi,
adjunction and the geometric lemma give a conjugate of the first
quasicuspidal datum as a quotient of a refined Jacquet module of `A`.

For two products of segment socles on a locally split cocycle family at a
common faithful coefficient character,
`KPMultisegmentOrdering.segmentWords_interleave_of_common_subrepresentation`
assumes positive total rank and a common irreducible subrepresentation.
It also assumes `KPTensorFactorsFor`, skew-symmetry of `H` with left
radical the subgroup of `n`-th powers, the diagonal cocycle identity for
`torusPairing H c`, and shape comparisons with trivial cochains for every
positive rank. The proof applies transport to the cuspidal inductions of
the segment members.
Each segment socle has weak cuspidal support of constant rank within its
block. That block rank and its degree recover the refinement, and the
refined Jacquet quotient reads the rank-tagged weak classes of the
members of each segment in order.
The concatenation of the first product's segment words is therefore an
interleaving of the second product's segment words. The ranks of the
members can vary between segments.

This is the covered analogue of the geometric lemma comparison of
Jacquet constituents in Mínguez–Sécherre, *Représentations banales de
GL_m(D)*, §§5.5–5.6, pp. 692–693. The witness predicate and the transport
are derived formulations for this comparison.
[Mínguez–Sécherre](https://doi.org/10.1112/S0010437X12000590)

Kaplan–Lapid–Zou refer to that argument for the uniqueness part of
Theorem 7.5, p. 1084. The Lean proof uses relative adjunction and the
comparison of weak factor classes for conjugate metaplectic tensors.
[Kaplan–Lapid–Zou](https://doi.org/10.1090/ert/659)
