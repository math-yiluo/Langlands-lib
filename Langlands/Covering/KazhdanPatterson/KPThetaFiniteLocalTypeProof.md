# Finite tensor factorization from residue regularity and isotypy

`kpThetaFiniteLocalTypeStatement` proves `KPThetaFiniteLocalTypeStatement`,
the local input to the finite-place factorization in Kazhdan and Patterson,
*Metaplectic forms*, Theorem II.2.1 (§ II.2, p. 118). The standard
intertwiner images are irreducible, their endomorphisms are scalars, and
the lifted adelic levels have fixed spaces of dimension at most one at
almost every finite place.

In positive matrix size, `kpFinitePlaceImageType_of_pos` supplies
irreducibility and scalar endomorphisms, and
`eventually_kpFinitePlaceImageFixedLine` supplies the cofinite bound.
In size zero, `IsKPFinitePlaceExceptionalRealization` supplies a Haar
measure and the integral formula for the local intertwiner.
`kpZeroSizeImageIsLine` gives a complex linear equivalence from its
image to the complex numbers. The same vector space carries the
adelic-factor action, so the equivalence gives irreducibility.
Admissibility and Schur's lemma give the endomorphism condition.
Every nonzero vector spans this image, giving the fixed-space bound
at every finite place.

`KPThetaFiniteFactorizationFromResidueAndComponents` states that the
exceptional residue statement and the single-place isotypy statement imply
the finite tensor factorization. The proof applies
`kpThetaFiniteFactorizationReduction` using the local type theorem above.
