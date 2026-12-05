# Multiplicity one in the Jacquet module of a conjugated induction

Let \(F\) be a nonarchimedean local field and \(n\) an integer that is nonzero in \(F\). For every
\(s\) let \(\widetilde{\mathrm{GL}}_s(F)\) be the cover of \(\mathrm{GL}_s(F)\) given by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, with local split data `D s` and faithful coefficient
character \(\varepsilon\). For a set \(I\) of simple roots, \(\widetilde M_I\) = `kpStandardLevi`
is the covered standard Levi. \(i^{G}_{A}\) and \(r^{G}_{I}\) are normalized induction to and the
normalized Jacquet functor from the whole cover (`kpLeviInduction`, `kpLeviJacquet` with
`Finset.subset_univ`).

The normalized induction \(\bar\imath_B(\tau)\) from the opposite parabolic is identified with the
induction \(i^{G}_{A}({}^{w^{-1}}\tau)\) from the standard parabolic of the reversed block shape, where
\(w\) lifts the permutation matrix reversing the order of the blocks. This identification is
Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
Proposition 5.2(3), equation (5.2) and its proof (p. 1069). It is carried out in
`KPJacquetInductionSupportCriterionProof`; this module works only with the standard induction
\(i^{G}_{A}({}^{w^{-1}}\tau)\) along the source shape \(A\) of the inverse conjugate. It proves
the multiplicity statement of the support criterion for \(\tau\) in
\(r^{G}_{I}\bigl(i^{G}_{A}({}^{w^{-1}}\tau)\bigr)\). The count uses the geometric-lemma
filtration of the same paper, Proposition 5.7 (p. 1071), for standard induction along \(A\) and
the standard Jacquet functor along \(I\), and follows the argument of `KPJacquetInductionCount`,
with the term of the minimal representative \(w_0\) of \(w\) playing the role of the identity.

## Helper results

- `eq_one_of_mem_blockWeyl_of_strictMono`: a permutation that preserves every block of a block
  shape and is increasing on every block is the identity. The proof is by well-founded induction
  on the coordinates.
- `mem_kpStandardLevi_iff_of_projection_eq`: membership in a covered standard Levi depends only
  on the image in \(\mathrm{GL}_r(F)\).
- `conjugationFunctorObjIsoOfEq`: conjugation by equal elements gives isomorphic
  representations.
- `kpGeometricConjugateGradeIso`: if the two root sets of a term of the geometric lemma are the
  whole source and target Levis \(A\) and \(A'\), the term
  \(i^{A'}_{A'}\bigl({}^g r^{A}_{A}\rho\bigr)\) is isomorphic to \({}^g\rho\).

## Main theorem

`hasJordanHolderMultiplicity_kpLeviJacquet_kpLeviInduction_conj_of_diagonal`. Let \(I\) be a set
of simple roots whose block shape is nonempty, and let
\(\tau = (\pi_1 \otimes \cdots \otimes \pi_k)_\omega\) be a metaplectic tensor product of
irreducible genuine representations on \(\widetilde M_I\). Let \(A\) be a set of simple roots and
\(w_0\) a minimal representative for the block shapes of \(A\) and \(I\). Let \(w\) lie over the
permutation matrix of \(w_0\) with \(x \in \widetilde M_A \iff w x w^{-1} \in \widetilde M_I\).
Assume that every support matrix (`IsKPSupportMatrix`) of \(\pi\) is diagonal, and that map data
with cochain \(1\) exist for every block shape of positive rank. Then \(\tau\) occurs with
Jordan–Hölder multiplicity one in \(r^{G}_{I}\bigl(i^{G}_{A}({}^{w^{-1}}\tau)\bigr)\).

## Proof

Write \(\tau' = {}^{w^{-1}}\tau\), an irreducible representation of \(\widetilde M_A\). Then
\({}^w\tau' \cong \tau\) (`Aubert.General.conjugationFunctorCompIsoApp`,
`conjugationFunctorInnerIso`). By `blocksInto_of_kpStandardLevi_conj`, \(w_0\) carries the blocks of
\(A\) into those of \(I\), and \(w_0^{-1}\) the blocks of \(I\) into those of \(A\).

1. \(X = r^{G}_{I}(i^{G}_{A}\tau')\) has finite length
   (`kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_isIrreducible`). The geometric lemma
   (`kpLeviGeometricLemma`) filters \(X\) with terms indexed by the minimal representatives for
   \(A\) and \(I\). The term of \(w'\) is isomorphic to
   \(i^{I}_{J_{w'}}\bigl({}^g r^{A}_{I_{w'}}\tau'\bigr)\) for a lift \(g\) of the permutation matrix
   of \(w'\).
2. *The term of \(w_0\).* Here \(g\) and \(w\) have the same image in \(\mathrm{GL}_r(F)\), so they
   conjugate the covered standard Levis in the same way
   (`mem_kpStandardLevi_iff_of_projection_eq`). Hence \(I_{w_0} = A\) and \(J_{w_0} = I\)
   (`eq_of_forall_mem_kpStandardLevi_iff`). The term is isomorphic to
   \({}^g\tau' \cong {}^{g w^{-1}}\tau \cong \tau\), because \(g w^{-1}\) lies over the identity
   matrix and hence in \(\widetilde M_I\). So \(\tau\) occurs in it once.
3. *Other terms.* Suppose \(w' \ne w_0\) and \(\tau\) is a subquotient of the term of \(w'\).
   `exists_cuspidalData_of_isSubquotient_kpGeometricGrade` gives a cuspidal datum
   \((J_0, \rho_c)\), \(J_0 \subseteq A\), with \(\tau' \hookrightarrow i^{A}_{J_0}\rho_c\) and
   \(\tau\) a subquotient of \(i^{I}_{w'J_0}({}^g\rho_c)\). Conjugating the embedding by \(w\) and
   applying `kpLeviInductionConjugationIso` (with \(w_0\) minimal for \(J_0\) and \(I\) by
   `IsMinimalRepresentative.kp_mono`) gives
   \(\tau \hookrightarrow i^{I}_{w_0J_0}({}^w\rho_c)\). The representation \({}^w\rho_c\) is
   cuspidal (`IsKPStandardCuspidal.of_conjugate`). The second datum is
   \({}^g\rho_c \cong {}^{h}({}^w\rho_c)\) with \(h = g w^{-1}\), which lies over the permutation
   matrix of \(u = w' w_0^{-1}\) (`conjugationFunctorObjIsoOfEq`).
   The permutation \(u\) is increasing on the blocks of \(I\). Indeed, \(w_0^{-1}\) is increasing on
   them and carries each into a block of \(A\), on which \(w'\) is increasing
   (`IsMinimalRepresentative.inv_lt_of_lt`, `IsMinimalRepresentative.lt_of_lt`).
   `exists_isKPSupportMatrix_of_rootData` gives a support matrix of \(\pi\), which is diagonal by
   hypothesis, so \(u\) preserves the blocks of \(I\). By `eq_one_of_mem_blockWeyl_of_strictMono`,
   \(u = 1\), that is \(w' = w_0\), a contradiction. So \(\tau\) occurs zero times in this term.
4. *Counting.* By `jordanHolderFiltrationAdditivity`, \(\tau\) occurs in \(X\) as many times as
   there are terms with \(w' = w_0\), and there is exactly one.
