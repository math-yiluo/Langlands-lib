# Proof of the support criterion for multiplicity one in Jacquet modules of products

This module proves `KPJacquetInductionSupportCriterionStatement` (module
`KPJacquetInductionSupportCriterionStatement`) as `kpJacquetInductionSupportCriterion`.

Let \(G_s\) be the Kazhdan–Patterson cover of \(\mathrm{GL}_s(F)\) of the statement, \(B\) a
nonempty block shape of \(r\), and \(\tau = (\pi_1 \otimes \cdots \otimes \pi_k)_\omega\) a
metaplectic tensor product of irreducible genuine representations. Assume every support matrix
(`IsKPSupportMatrix`) of \(\pi\) is diagonal. The theorem says that \(\tau\) occurs with
Jordan–Hölder multiplicity one in \(r_B(i_B(\tau))\) and in \(r_B(\bar\imath_B(\tau))\).

The argument is that of Mínguez, Proposition 2.1, followed by Kaplan, Lapid and Zou for
metaplectic covers (Proposition 5.7 and the coordinate version after it). The Jacquet module of
an induced representation is filtered by the terms of the geometric lemma (Bernstein and
Zelevinsky; in coordinates, Zelevinsky §1.6). The term of the identity is \(\tau\). If a term of
another Weyl element contained \(\tau\), the cuspidal supports of the pieces would form a support
matrix that is not diagonal.

The Lean proof does not compute the terms of the geometric lemma as products. Instead, when
\(\tau\) is an irreducible subquotient of a term, it finds an irreducible cuspidal \(\rho_c\) on a
standard Levi \(J_0\) such that the inducing representation embeds into the induction of
\(\rho_c\) from \(J_0\), and \(\tau\) is a subquotient of the induction of the conjugate
\({}^g\rho_c\) from \(wJ_0\). For the standard parabolic the inducing representation is \(\tau\)
itself. For the opposite parabolic it is a conjugate of \(\tau\), and conjugating back embeds
\(\tau\) into an induction of a conjugate of \(\rho_c\). The support matrix is built from these
two occurrences of \(\tau\).

## The proof in this module

1. *Map data.* For the Steinberg cocycles of the statement, every block shape of positive rank
   has map data with cochain \(1\) (`kpSteinbergBlockMapData`, whose cochain is \(1\) by
   definition). Its hypothesis, skew-symmetry of the Hilbert symbol parameter, is
   `hilbertParameter_skew`.
2. *Root sets.* Write \(B\) as the block shape `kpRootShape r I` of a set \(I\) of simple roots
   (`kpRootShape_leviRootSubsetEquiv`).
3. *The standard parabolic.* `kpNormalizedJacquetWholeLeviIso` and
   `kpNormalizedInductionWholeLeviIso` identify \(r_B(i_B(\tau))\) with
   \(r^{G}_{I}(i^{G}_{I}\tau)\) in the standard Levi family (`kpLeviJacquet`,
   `kpLeviInduction`). Multiplicities transfer along the resulting equivalence
   (`equivJordanHolderMultiplicityTransport`). The multiplicity there is one by
   `hasJordanHolderMultiplicity_kpLeviJacquet_kpLeviInduction_of_diagonal`.
4. *The opposite parabolic.* Let \(w\) lift the matrix of the permutation
   `BlockShape.reversePermutation` that reverses the order of the blocks, and let \(A\) be the
   root set of the reversed shape. As in `kpOppositeNormalizedInduction_cosocle_of_jacquetMultiplicityOne`,
   \(\bar\imath_B(\tau)\) is identified with the induction along the standard parabolic of the
   reversed shape of the conjugate \({}^{w^{-1}}\tau\); this is the identification of
   Kaplan, Lapid and Zou, Proposition 5.2(3), equation (5.2). This uses
   `ClosedSemidirect.Triple.trivialRadicalNormalizedInductionIso`,
   `inductionConjugationIsoApp`, `kpParabolic_reversal_conjugation`,
   `kpLevi_reversal_conjugation` and `kpRadical_reversal_conjugation`. That induction is
   identified with \(i^{G}_{A}({}^{w^{-1}}\tau)\) by `kpParabolicInductionWholeLeviIso` and
   `pullbackShapeConjugationIso`. The reversal permutation is a minimal representative for the
   reversed and the original shapes (`isMinimalRepresentative_reverse_reversePermutation`). So
   `hasJordanHolderMultiplicity_kpLeviJacquet_kpLeviInduction_conj_of_diagonal` gives multiplicity
   one.

## The supporting modules

- `KPLeviConjugateInduction`: conjugation of a covered Levi induction by a lift of a minimal
  permutation.
- `KPJacquetFiniteLength`: finite length of inductions and Jacquet modules of irreducible
  representations.
- `KPGeometricGradeCuspidalData`: let \(\tau'\) be an irreducible subquotient of the term
  \(i^{A'}_{J_w}({}^g r^{A}_{I_w}\rho)\) of the geometric lemma for an irreducible inducing
  representation \(\rho\). Then there is an irreducible cuspidal \(\rho_c\) on a standard Levi
  \(J_0 \subseteq I_w\) with two separate occurrence relations: \(\rho\) embeds into the induction
  \(i^{A}_{J_0}(\rho_c)\), and \(\tau'\) is a subquotient of the induction
  \(i^{A'}_{wJ_0}({}^g\rho_c)\) of the conjugate. The second relation concerns the chosen
  constituent \(\tau'\), not the whole term. In the counts, \(\rho\) is \(\tau\) itself for the
  standard parabolic and the inverse conjugate of \(\tau\) for the opposite one.
- `KPCoveredLeviTensorDecomposition`: every irreducible admissible genuine representation of a
  covered Levi is a metaplectic tensor product.
- `KPRelativeJacquetTensorSubquotient`, `KPMetaplecticTensorFactorCuspidality` and
  `KPRefinedInductionWeakSupport`: for an embedding of \(\tau\) into the induction of a
  quasicuspidal metaplectic tensor product, the factor classes in each block form a weak cuspidal
  support of the corresponding \(\pi_i\).
- `KPConjugateFactorClasses`: conjugation by a Weyl element permutes the factor classes of a
  metaplectic tensor product.
- `KPSupportMatrixCombinatorics`: the flow matrix of the factor classes under a permutation, with
  its row, column and partial row sums.
- `KPSupportMatrixCut`: the third condition of a support matrix for one row.
- `KPConjugateDataSupportMatrix` and `KPRootDataSupportMatrix`: two conjugate cuspidal data of
  \(\tau\) give a support matrix, which is diagonal only if the permutation preserves the blocks.
- `KPJacquetInductionCount` and `KPConjugateJacquetInductionCount`: the counts of multiplicities
  over the filtration of the geometric lemma.

## Sources

* E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023): Proposition 5.2(3) and equation (5.2) (opposite induction as standard induction of a
  conjugate, p. 1069); §5.4 (weak cuspidal supports); §5.5, Proposition 5.7 (the geometric-lemma
  filtration) and the paragraph after it (p. 1071).
* A. Mínguez, *Sur l'irréductibilité d'une induite parabolique*, J. Reine Angew. Math. 629
  (2009), §2, Proposition 2.1.
* A. V. Zelevinsky, *Induced representations of reductive p-adic groups. II*, Ann. Sci. École
  Norm. Sup. (4) 13 (1980), §1.6.
* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups. I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §2 (the geometric lemma and cuspidal supports).
