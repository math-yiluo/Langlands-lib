# Aligned origins from a square of matrix norms

`LeviAlignedOriginsStatement` gives the origin comparison needed to
construct the endoscopic Levi embedding in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.3, p. 60
following (1). It is a derived result in matrix coordinates.

Work over a field of characteristic zero. Fix a Levi chart, a matrix
norm for the Levi datum and one for the ambient datum. Assume their
cocharacter maps satisfy `NormSquare` for a lattice isomorphism $f$ of
the two target tori. Suppose a homomorphism $i:J\to H$ over the ground
field induces $f$ on cocharacters of the pinned geometric tori.

Then the two geometric norm charts admit `LeviNorm.AlignedOrigins` for
`A.normInclusion` and $i$. The ambient origin is the one in the ambient
norm chart. The Levi origin is a translate of its chart origin by a
central geometric point of the Levi. Alignment includes comparison of
both torus maps, twisted conjugacy of the two source origins under the
Levi inclusion and compatibility of the Galois corrections up to a
point of the ambient source torus.

The assumptions concern only the two matrix norms and the realization
of the lattice comparison. For a closed target inclusion,
`LeviSpaceEmbeddingStatement` applies at the resulting origins once the
induced spaces and independence of the torus formulas are given.
