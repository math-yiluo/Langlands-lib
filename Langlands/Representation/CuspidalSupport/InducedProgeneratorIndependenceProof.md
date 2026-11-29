# Independence of the induced progenerator

`Langlands.Aubert.General.RepresentedParabolic.inducedProgeneratorIndependence`
proves `InducedProgeneratorIndependenceStatement.{u, v}`. The proposition
compares the normalized inductions of a norm-kernel summand induction for
arbitrary rational parabolics with conjugate Levi embeddings. The second
induction uses the pullback along the specified inverse conjugation.

The proof supplies the joint special compact basis theorem to
`maximalLeviReducibilityFromJointBasis` to obtain the maximal-Levi reducibility
criterion of VII.1.3. It applies
`inducedProgeneratorMaximalOpposite_of_maximalLeviReducibility` to compare
inductions from opposite maximal parabolics. That comparison uses the
identity grades of the Jacquet filtrations and first adjointness to construct
maps both ways, then tests the composites on inductions of irreducible Levi
quotients. [Opposite maximal comparison](InducedProgeneratorRankOneComparison.md)

`inducedProgeneratorIndependence_of_maximalOpposite` carries the local
comparison along a gallery of parabolics with common Levi, applying
transitivity of induction at each step. Conjugation of normalized induction
transports the comparison to the original parabolics with the specified
conjugate Levi embeddings. [Gallery reduction](InducedProgeneratorIndependenceReduction.md)

The target combines the Lemma, Proposition and Corollary of David Renard,
*Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, VI.10.1 (printed p. 207, PDF p. 213).
