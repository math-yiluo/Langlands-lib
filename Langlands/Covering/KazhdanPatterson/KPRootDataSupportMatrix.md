# Support matrices from two cuspidal data of the standard Levi family

Let \(F\) be a nonarchimedean local field and \(n\) an integer that is nonzero in \(F\). For every
\(s\) let \(\widetilde{\mathrm{GL}}_s(F)\) be the cover of \(\mathrm{GL}_s(F)\) given by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, with local split data `D s` and faithful coefficient
character \(\varepsilon\). For a set \(J\) of simple roots, \(\widetilde M_J\) =
`kpStandardLevi` is the covered standard Levi, and \(i^{I}_{J}\) = `kpLeviInduction` is
normalized induction between covered standard Levis.

This module restates `exists_isKPSupportMatrix_of_conjugateData` (module
`KPConjugateDataSupportMatrix`) in the form produced by the analysis of a term of the geometric
lemma (`exists_cuspidalData_of_isSubquotient_kpGeometricGrade`): a cuspidal datum of \(\tau\) and
its conjugate by a lift of a permutation.

## Helper results

- `genuineSmoothProperty_conjugationFunctor`: conjugation by an element \(g\) of the cover carries
  genuine representations of a covered Levi to genuine representations, because the coefficients
  \(\mu_n\) are central and so fixed by \(g\).
- `genuineSmoothProperty_refinedCoveredFineJacquet`: the relative normalized Jacquet module
  `refinedCoveredFineJacquetFunctor` of a genuine representation is genuine. The central
  coefficients act on the Jacquet module by the same scalar
  (`refinedCoveredJacquet_center_smul`), read through the coinvariant description
  `refinedCoveredJacquetCoinvariantEquiv`.
- `conjugationPullbackShapeIso`: conjugation by \(g\) commutes with reading a representation of a
  covered standard Levi \(\widetilde M_J\) on the covered Levi of a block shape equal to the shape
  of \(J\) (`kpShapeLeviEquiv`).
- `IsKPStandardCuspidal.of_iso`: standard cuspidality (vanishing of the proper Jacquet modules) is
  invariant under isomorphism.

## Main theorem

`exists_isKPSupportMatrix_of_rootData`. Let \(I\) be a set of simple roots whose block shape
\(B\) = `kpRootShape r I` is nonempty, and let
\(\tau = (\pi_1 \otimes \cdots \otimes \pi_k)_\omega\) be a metaplectic tensor product of
irreducible genuine representations \(\pi_i\) on \(\widetilde M_I\). Assume:

- \(\rho\) is an irreducible cuspidal representation (`IsKPStandardCuspidal`) of
  \(\widetilde M_{J_1}\), \(J_1 \subseteq I\), and \(\tau\) is a subrepresentation of
  \(i^{I}_{J_1}\rho\);
- \(g\) lies over the permutation matrix of a permutation \(u\), satisfies
  \(\widetilde M_{J_2} = g \widetilde M_{J_1} g^{-1}\) with \(J_2 \subseteq I\), and \(\tau\) is a
  subquotient of \(i^{I}_{J_2}({}^g\rho)\);
- \(u\) is increasing on every block of \(B\);
- map data with cochain \(1\) exist for every block shape of positive rank.

Then there is a support matrix (`IsKPSupportMatrix`) of the family \(\pi\), and if it is
diagonal then \(u\) preserves the blocks of \(B\).

## Proof

1. The block shapes of \(J_1\) and \(J_2\) refine \(B\)
   (`Aubert.exists_refinement_of_cuts_subset`, `kpRootShape_cuts_subset`). So there are
   refinements \(S_1\), \(S_2\) of \(B\) with \(B.\mathrm{flatten}\,S_a\) the shape of \(J_a\).
   Read \(\rho\) and \({}^g\rho\) on the covered Levis of these shapes as \(X_1\) and \(X_2\).
   They are irreducible, and \({}^g X_1 \cong X_2\) by `conjugationPullbackShapeIso`.
2. The embedding \(\tau \hookrightarrow i^{I}_{J_1}\rho\) gives an injective map \(\iota\) from
   \(\tau\) to the relative induction of \(X_1\) along \(S_1\) (`refinedCoveredInductionKPLeviIso`,
   `SmoothRep.pullbackSymmIso`). By the first adjunction (`refinedCoveredFirstAdjunction`),
   \(\iota\) corresponds to a nonzero map from the relative Jacquet module of \(\tau\) to \(X_1\).
   It is surjective because \(X_1\) is irreducible. Hence \(X_1\) is genuine by
   `genuineSmoothProperty_refinedCoveredFineJacquet`, and \(X_2 \cong {}^g X_1\) is genuine by
   `genuineSmoothProperty_conjugationFunctor`.
3. \(X_1\) is quasicuspidal on the covered Levi of its shape
   (`isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape`).
4. \({}^g\rho\) is cuspidal (`IsKPStandardCuspidal.of_conjugate`, with \(g\) in the whole cover
   \(\widetilde M_{\mathrm{univ}}\) by `kpStandardLevi_univ`). The irreducible representation
   \(\tau\) is a subquotient of \(i^{I}_{J_1}\rho\) and of \(i^{I}_{J_2}({}^g\rho)\). By part 3 of
   the cuspidal theory of the standard Levi family (`kpLeviCuspidalTheory`, applied inside
   \(\widetilde M_I\)), there is \(x \in \widetilde M_I\) over the permutation matrix of a
   permutation \(v\), with \(\widetilde M_{J_2} = x \widetilde M_{J_1} x^{-1}\) and
   \({}^g\rho \cong {}^x\rho\). Since the permutation matrix of \(v\) lies in the Levi of \(B\), \(v\)
   preserves the blocks of \(B\) (`CuspidalSupport.permutation_mem_levi_iff`). Moreover
   \({}^x X_1 \cong X_2\).
5. Both \(u\) and \(v\) carry the blocks of the shape of \(J_1\) onto those of \(J_2\)
   (`conjugatesLevi_of_conj_mem_iff`). `exists_isKPSupportMatrix_of_conjugateData` now applies.
