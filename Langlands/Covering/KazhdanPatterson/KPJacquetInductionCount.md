# Multiplicity one in the Jacquet module of an induced metaplectic tensor product

Let \(F\) be a nonarchimedean local field and \(n\) an integer that is nonzero in \(F\). For every
\(s\) let \(\widetilde{\mathrm{GL}}_s(F)\) be the cover of \(\mathrm{GL}_s(F)\) given by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, with local split data `D s` and faithful coefficient
character \(\varepsilon\). For a set \(I\) of simple roots, \(\widetilde M_I\) = `kpStandardLevi`
is the covered standard Levi. \(i^{G}_{I}\) and \(r^{G}_{I}\) are normalized induction to and the
normalized Jacquet functor from the whole cover \(\widetilde M_{\mathrm{univ}}\)
(`kpLeviInduction`, `kpLeviJacquet` with `Finset.subset_univ I`).

The module proves the multiplicity statement of the support criterion for the standard
parabolic (Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
(2023), §5.5, the geometric-lemma filtration of Proposition 5.7 and the coordinate version in
the paragraph after it, p. 1071; Mínguez, Proposition 2.1, for linear groups). The proof
follows the coordinate form of the geometric lemma.

## Results

- `eq_of_forall_mem_kpStandardLevi_iff`: two sets of simple roots with the same covered standard
  Levi are equal. Permutation matrices lift to the cover, and a permutation matrix lies in a
  standard Levi exactly when the permutation preserves its blocks
  (`CuspidalSupport.permutation_mem_levi_iff`). The block Weyl groups therefore agree, and with
  them the cuts of the two block shapes (`Geometric.blockWeyl_le_iff_cuts_subset`,
  `kpRootShape_cuts`).
- `kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_isIrreducible`: for an irreducible \(\tau\)
  of \(\widetilde M_I\) and \(I, J \subseteq K\), the representation \(r^{K}_{J}(i^{K}_{I}\tau)\)
  has finite length. Embed \(\tau\) into the induction of a cuspidal datum
  (`kpLeviCuspidalTheory`, part 1), use transitivity of induction and exactness of both
  functors, and apply `kpLeviJacquet_kpLeviInduction_hasFiniteLength`.
- `kpGeometricIdentityGradeIso`: if the two root sets of a term of the geometric lemma are both
  \(I\) and its element \(g\) lies in \(\widetilde M_I\), the term
  \(i^{I}_{I}\bigl({}^g r^{I}_{I}\rho\bigr)\) is isomorphic to \(\rho\). This uses
  `kpLeviInductionSelfIso`, `kpLeviJacquetSelfIso` and `conjugationFunctorInnerIso`.

## Main theorem

`hasJordanHolderMultiplicity_kpLeviJacquet_kpLeviInduction_of_diagonal`. Let \(I\) be a set of
simple roots whose block shape `kpRootShape r I` is nonempty, and let
\(\tau = (\pi_1 \otimes \cdots \otimes \pi_k)_\omega\) be a metaplectic tensor product of
irreducible genuine representations on \(\widetilde M_I\). Assume that every support matrix
(`IsKPSupportMatrix`) of \(\pi\) is diagonal, and that map data with cochain \(1\) exist for every
block shape of positive rank. Then \(\tau\) occurs in \(r^{G}_{I}(i^{G}_{I}\tau)\) with Jordan–Hölder multiplicity
one (`HasJordanHolderMultiplicity`).

## Proof

1. \(X = r^{G}_{I}(i^{G}_{I}\tau)\) has finite length. The geometric lemma
   (`kpLeviGeometricLemma`) gives a filtration of \(X\) whose terms are indexed by the minimal
   double coset representatives \(w\) (`KPLeviMinimalReps I I univ`). The term of \(w\) is
   isomorphic to \(i^{I}_{J_w}\bigl({}^g r^{I}_{I_w}\tau\bigr)\) for a lift \(g\) of the
   permutation matrix of \(w\). Each term has finite length, as a subquotient of \(X\)
   (`ObjectRepFiltration.smoothGradedObject_isSubquotient`).
2. *The identity.* For \(w = 1\), \(g\) lies over the identity matrix, so it lies in every covered
   standard Levi. The conditions of the geometric lemma then force
   \(\widetilde M_{I_w} = \widetilde M_{J_w} = \widetilde M_I\), hence \(I_w = J_w = I\) by
   `eq_of_forall_mem_kpStandardLevi_iff`. By `kpGeometricIdentityGradeIso` the term is isomorphic
   to \(\tau\), so \(\tau\) occurs in it exactly once
   (`Classification.UnlinkedSocleProduct.hasJordanHolderMultiplicity_one`).
3. *Other terms.* Suppose \(w \ne 1\) and \(\tau\) is a subquotient of the term of \(w\)
   (`SmoothRep.compositionMultiplicity_pos_iff_isSubquotient`).
   `exists_cuspidalData_of_isSubquotient_kpGeometricGrade` gives a cuspidal datum
   \((J_0, \rho_c)\) of \(\tau\) with \(\tau\) a subquotient of
   \(i^{I}_{wJ_0}({}^g\rho_c)\). Since \(w\) is a minimal representative, it is increasing on the
   blocks of \(I\), so `exists_isKPSupportMatrix_of_rootData` gives a support matrix. That matrix is
   diagonal by hypothesis, so \(w\) preserves the blocks of \(I\), and a minimal representative that
   does so is the identity (`eq_one_of_isMinimalRepresentative_of_mem_blockWeyl`). This is a
   contradiction, so \(\tau\) occurs zero times in the term of \(w\).
4. *Counting.* Additivity of multiplicities over filtrations (`jordanHolderFiltrationAdditivity`)
   gives a composition series of \(X\) in which \(\tau\) occurs as many times as the number of
   terms with \(w = 1\). The identity is a minimal representative, and the terms are indexed
   bijectively by the minimal representatives, so this number is one.
