# Block induction from a minimal identity Jacquet piece

Suppose a normalized induction is irreducible, and the source and target
Levis have a common refinement given by their intersection. The identity
geometric piece induces the source's fine Jacquet module to the target Levi.
`kpIdentityRefinementGeometricPieceIso` compares this piece with the induction
of an isomorphic model on the common covered Levi.

`isIrreducible_blockInduction_of_identityRefinement` uses an irreducible
normalized source induction, a two-block target, a scalar cut of its weak
support and the scalar action on the fine factors of the selected target block.
The identity piece occurs in the target Jacquet module. The scalar cut gives
irreducibility of this piece when its scalar modulus is minimal. The
block-induction comparison then gives irreducibility of the individual
normalized inductions from the prescribed genuine tensors on the refined target
blocks. The comparison uses cochain-one maps and the scalar compatibility
provided by the fine tensor.

The argument combines the identity case of the geometric lemma in Kaplan,
Lapid and Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*,
Proposition 5.7, p. 1071, with the scalar cut and block-induction comparison.
