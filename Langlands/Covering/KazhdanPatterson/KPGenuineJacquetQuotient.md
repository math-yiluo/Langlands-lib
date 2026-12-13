# Genuine quotients of normalized Jacquet modules

`IsKPGenuineInducingQuotient` records an irreducible genuine smooth Levi representation and the existence of a surjection from the normalized Jacquet module of a given genuine representation. The formulation uses the actual lifted standard parabolic and its normalized functors over a nonarchimedean local field.

For an irreducible ambient representation with nonzero Jacquet module, `exists_kpGenuineInducingQuotient` takes an irreducible quotient. Indeed the ambient representation is finitely generated over the group algebra, and compactness of the parabolic quotient implies finite generation of its Jacquet module over the Levi group algebra. The genuine coefficient action descends by surjectivity. Under normalized Frobenius reciprocity this surjection gives a nonzero map into induction, which is injective by irreducibility of the source. This yields `IsKPGenuineInducingQuotient.embedding`.

In rank two the only positive two-block decomposition has sizes $(1,1)$. The maximal Jacquet criterion then implies that every irreducible genuine representation which is not quasicuspidal has a nonzero Borel Jacquet module. `exists_rankTwo_genuine_torus_quotient` thus supplies a genuine irreducible quotient on the covered diagonal torus.
