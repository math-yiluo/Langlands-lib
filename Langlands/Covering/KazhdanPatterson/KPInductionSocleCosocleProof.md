# Socle of induction and cosocle of opposite induction from Jacquet multiplicity one (proof)

This file proves `KPInductionSocleCosocleOfJacquetMultiplicityOneStatement`
(module `Langlands.Covering.KazhdanPatterson.KPInductionSocleCosocleStatement`) as the theorem
`kpInductionSocleCosocleOfJacquetMultiplicityOne`. This is the analogue of Mínguez, Lemme 2.3
(its submodule case, and its quotient case with the standard and opposite parabolics exchanged)
for a central cover \(\tilde G\) of
\(\mathrm{GL}_r(F)\) by \(\mu_n(F)\) with local split data `D`, \((n:F)\ne 0\), a faithful
character `ε` and a block shape \(B\).

Throughout, \(S\) is the covered standard parabolic triple `kpParabolicTriple σ D hn B` and
\(T\) is the covered opposite parabolic triple `kpOppositeParabolicTriple σ D hn B`.
\(J\) is the normalized Jacquet functor `jacquetFunctor` of the semidirect decomposition of
\(S\). The underlying functor of the genuine Jacquet module `kpNormalizedJacquet σ D hn ε B`
is definitionally \(J\), so the multiplicity hypotheses of the statement are hypotheses about
\(J\).

## General lemmas

* `nontrivial_of_exactImage_multiplicity_one`: if an exact functor (in the sense of
  `Derivative.Mirabolic.MapsShortExactIntertwiners`) sends a smooth representation \(A\) to a
  representation in which an irreducible \(T\) has Jordan–Hölder multiplicity one, then
  \(A\ne 0\). The multiplicity is positive, so \(T\) is a subquotient of the image. An exact
  functor sends zero to zero.
* `isSubquotient_jacquetFunctor_of_injective_induction`: for any closed semidirect triple
  with unimodular radical, an irreducible inducing representation \(A\) is a quotient of the
  Jacquet module of every irreducible \(W\) that embeds in the normalized induction of \(A\).
  The embedding is nonzero because \(W\ne 0\). Its adjoint under the first adjunction
  `firstAdjointnessAdjunction` is nonzero, since normalized induction is a right adjoint and
  therefore preserves zero morphisms. A nonzero map onto the irreducible \(A\) is surjective.

## Finite length

* `kpLeviInduction_univ_hasFiniteLength`: for an irreducible representation \(\rho\) of a
  covered standard Levi \(\tilde M_I\), the induction \(i^{G}_I\rho\) to the whole cover
  (`kpLeviInduction` along `Finset.subset_univ I`) has finite length. By part 1 of
  `kpLeviCuspidalTheory` (at \(K=I\)), \(\rho\) embeds in \(i^I_{I'}\rho'\) for an
  irreducible cuspidal \(\rho'\). Induction \(i^G_I\) is exact
  (`kpLeviInduction_mapsShortExactIntertwiners`, with the continuity of the Levi projection
  from `kpLeviParabolicGeometry`), so it preserves this embedding
  (`ExactSmoothTransport.map_injective`). Induction in stages (`kpLeviParabolicStages`)
  identifies \(i^G_I i^I_{I'}\rho'\) with \(i^G_{I'}\rho'\), which has finite length by part 2
  of `kpLeviCuspidalTheory`. A subrepresentation of a finite-length representation has finite
  length.
* `kpParabolic_normalizedInduction_hasFiniteLength`: for every block shape \(C\) and every
  irreducible representation \(A\) of the covered Levi of \(C\), the normalized induction
  `normalizedInductionFunctor` along `kpParabolicTriple σ D hn C` has finite length. Write
  \(C\) as the shape of a root subset \(I\). `GroupTransport.inductionIsoApp` identifies the
  pullback of this induction along `kpWholeLeviEquiv σ D` (the whole covered standard Levi is
  the cover) with \(i^G_I A\). Pullback along a group isomorphism reflects finite length
  (`FiniteLengthAssembly.finiteLength_comp_surjective_iff`).

## Part 1: the socle of \(i_B(\tau)\)

`kpNormalizedInduction_socle_of_jacquetMultiplicityOne`. The radical of \(S\) is a limit of
compact subgroups (`kpParabolic_radical_isLimitOfCompactSubgroups`), hence unimodular. So the
underlying representation of \(i_B(\tau)\) is isomorphic to the normalized induction of
\(\tau\) along \(S\) (`trivialRadicalNormalizedInductionIso`). It therefore has finite length,
and \(J\) is exact (`jacquetFunctor_mapsShortExactIntertwiners`). By the first general lemma,
\(i_B(\tau)\ne 0\), so it has an irreducible subrepresentation \(X\)
(`exists_irreducible_subrepresentation_of_finiteLength`). By the second general lemma,
\(\tau\) is a subquotient of \(J(W)\) for every irreducible \(W\subset i_B(\tau)\).
`SmoothRep.multiplicity_one_of_exactImage` then gives:

* \(X\) has multiplicity one in \(i_B(\tau)\);
* every irreducible subquotient \(E\) of \(i_B(\tau)\) with \(\tau\) a subquotient of
  \(J(E)\) is isomorphic to \(X\).

In particular, every irreducible subrepresentation of \(i_B(\tau)\) is isomorphic to \(X\).

## Part 2: the cosocle of \(\bar i_B(\tau)\)

`kpOppositeNormalizedInduction_cosocle_of_jacquetMultiplicityOne`. Choose a lift \(w\) of the
block reversal matrix. The radical of \(T\) is a limit of compact subgroups
(`kpOppositeParabolic_radical_isLimitOfCompactSubgroups`), so the underlying representation of
\(\bar i_B(\tau)\) is the normalized induction of \(\tau\) along \(T\). Conjugation by
\(w^{-1}\) (`inductionConjugationIsoApp`, with `kpParabolic_reversal_conjugation`,
`kpLevi_reversal_conjugation` and `kpRadical_reversal_conjugation`) identifies it with the
normalized induction along `kpParabolicTriple σ D hn B.reverse` of the conjugate of \(\tau\).
The conjugate is irreducible (`isIrreducible_conjugationFunctor_obj_iff`), so
\(\bar i_B(\tau)\) has finite length. For every nonzero map \(q\) from \(\bar i_B(\tau)\) to a
representation \(Y\), \(\tau\) is a subquotient of \(J(Y)\)
(`kpUpperJacquet_hasOppositeInducingSubobject`). This replaces second adjointness, the source's
argument for this step. A
surjection onto an irreducible \(Y\) is nonzero. By the first general lemma,
\(\bar i_B(\tau)\ne 0\), so it has an irreducible quotient \(X\)
(`Classification.SegmentHeadSupport.exists_irreducible_quotient`).
`SmoothRep.multiplicity_one_of_exactImage` gives multiplicity one of \(X\) in
\(\bar i_B(\tau)\), and shows that every irreducible quotient is isomorphic to \(X\).

## Sources

* A. Mínguez, *Sur l'irréductibilité d'une induite parabolique*, J. Reine Angew. Math. 629
  (2009), §1, (1.1) and (1.2), and §2, Lemme 2.3 and its proof, p. 112. Registered source
  `minguez-2009-irreductibilite-induite`.
* E. Kaplan and D. Szpruch, *A note on the representation theory of central extensions of
  reductive p-adic groups*, Comm. Algebra 51 (2023), Theorem 3.7, p. 4369 (finite length of
  parabolic induction), and Theorem 3.10, p. 4370 (second adjointness).
* E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023), Proposition 5.2(6), Remark 5.3 and Lemma 5.8.
