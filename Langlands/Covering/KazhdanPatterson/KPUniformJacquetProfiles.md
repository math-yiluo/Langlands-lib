# Jacquet profiles of subquotients of a regular uniform induction

The module works on the covered Levi \(\widetilde M_I\) of the uniform block shape `BlockShape.uniform m d hd` of \(\mathrm{GL}_{md}\) (\(m\) blocks of size \(d\)). The cover is a Kazhdan–Patterson cover given by a central two-cocycle `σ` with values in the \(n\)-th roots of unity, a local splitting `D` and `hn : (n : F) ≠ 0`. For a block permutation \(e \in S_m\), \(\dot e\) is its canonical lift `kpUniformPermutationLift hd σ e` (module `KPUniformWeylCosets`). For a representation \(A\) of \(\widetilde M_I\), \(A^{\dot e}\) is the conjugate representation `(conjugationFunctor ė _).obj A`. \(r_I\) and \(i_I\) are the normalized Jacquet functor and normalized parabolic induction between \(\widetilde M_I\) and the whole cover (`kpLeviJacquet` and `kpLeviInduction` for `Finset.subset_univ I`). The local notation `Ind` stands for \(i_I\).

The module records the exponents of the Jacquet module along \(\widetilde M_I\) as block permutations. This is the usual bookkeeping of Jacquet modules of subquotients of a principal series (Bernstein–Zelevinsky geometric lemma, Frobenius reciprocity), here for a cuspidal datum on the uniform covered Levi with a regular central character.

## Profiles

`HasKPUniformProfile hd σ D hn A X e` says that a smooth representation \(X\) of the whole cover has a nonzero morphism \(r_I(X) \to A^{\dot e}\). It is a definition of this module; no hypotheses on \(A\) or \(X\) are built in.

- `kpUniformJacquet_exact`: \(r_I\) maps short exact sequences to short exact sequences. This is `kpLeviJacquet_mapsShortExactIntertwiners` with the parabolic geometry `kpLeviParabolicGeometry`.
- `HasKPUniformProfile.of_surjective`: if \(q : X \to Y\) is surjective and \(Y\) has the profile \(e\), so has \(X\). Exactness makes \(r_I(q)\) surjective, and the composite with the given map stays nonzero.
- `hasKPUniformProfile_iff_exists_hom` (Frobenius reciprocity): \(X\) has the profile \(e\) if and only if there is a nonzero morphism \(X \to i_I(A^{\dot e})\). The proof uses the first adjunction `kpLeviFirstAdjunction` \(r_I \dashv i_I\) and the fact that the adjunction bijection sends \(0\) to \(0\).

## Subquotients of the induction

The next three results assume that \(A\) is cuspidal (`IsKPStandardCuspidal σ D hn I A`) and that the center of \(\widetilde M_I\) acts on \(A\) by a character \(\chi\) that is regular (`IsKPUniformRegularCharacter hd σ χ`, module `KPRegularUniformInduction`). Then `kpUniformSelfJacquet_centralFiltration`, with the cuspidal geometric lemma `kpLeviCuspidalGeometricLemma`, filters \(r_I(i_I(A))\). Its graded pieces are the conjugates \(A^{\dot e}\), \(e \in S_m\), each once, and the center acts on them by pairwise distinct characters. The general lemmas of `Langlands.Representation.Filtration.CentralSplitInjection` turn this into statements about subrepresentations and quotients.

- `HasKPUniformProfile.of_injective`: for injective maps \(Z \to Y \to i_I(A)\), if \(Z\) has the profile \(e\), so has \(Y\). This is `exists_smoothGradedObject_hom_of_injective_comp` applied to the graded piece of index \(e\).
- `hasKPUniformProfile_or_of_isShortExact`: assume moreover that \(A\) is irreducible. For a short exact sequence \(0 \to Y \to i_I(A) \to Q \to 0\) and every \(e \in S_m\), \(Y\) or \(Q\) has the profile \(e\). This is `exists_smoothGradedObject_hom_of_isShortExact`; the graded piece of index \(e\) is nonzero because \(A\) is.
- `HasKPUniformProfile.of_socle`: assume that \(i_I(A)\) has finite length and that \(V\) is its irreducible socle (`IsIrreducibleSocle`). If \(V\) has the profile \(e\), then every \(Y\) with a nonzero morphism \(g : Y \to i_I(A)\) has the profile \(e\). The image of \(g\) is a nonzero subrepresentation of finite length, so \(V\) embeds into it (`IsIrreducibleSocle.finiteLengthSubobjectEmbedding`). `of_injective` gives the profile to the image and `of_surjective` passes it to \(Y\).

## Composition of the canonical lifts

- `kpUniformPermutationLift_mul_mem hd σ f e` from `KPUniformWords`: \((\dot{(f e)})^{-1} \, \dot e \, \dot f \in \widetilde M_I\) for \(e, f \in S_m\), where \(f e\) is the product in `Equiv.Perm (Fin m)` (first \(e\), then \(f\)). Projected to \(\mathrm{GL}_{md}\), the element is a permutation matrix that keeps every index in its block.
- `kpUniformConjCompIso`: the isomorphism \((A^{\dot f})^{\dot e} \cong A^{\dot{(f e)}}\). It composes `conjugationFunctorCompIsoApp` with `conjugationFunctorObjIsoOfInvMulMem` and the previous membership.
- `hasKPUniformProfile_conj_iff`: \(X\) has the profile \(e\) relative to \(A^{\dot f}\) if and only if it has the profile \(f e\) relative to \(A\).

## Block order of the profiles of an induction from an intermediate Levi

- `eq_of_hom_ne_zero_of_central`: let \(\chi\) be regular and let the center act on \(A\) by \(\chi\). Suppose the center acts on a representation \(V\) of \(\widetilde M_I\) by \(\chi \circ \mathrm{conj}_{\dot e_0}\). If some morphism \(V \to A^{\dot e}\) is nonzero, then \(e = e_0\). The center acts on \(A^{\dot e}\) by \(\chi \circ \mathrm{conj}_{\dot e}\) (`conjugationFunctor_obj_central`). A nonzero vector in the image therefore gives \(\chi \circ \mathrm{conj}_{\dot e} = \chi \circ \mathrm{conj}_{\dot e_0}\), and `injective_centralConj_of_regular` concludes.

- `HasKPUniformProfile.blockOrder`: let \(\tau\) be an irreducible cuspidal representation of \(\widetilde M_I\) and let \(J \supseteq I\). Let \(A\) be an admissible representation of \(\widetilde M_J\). Assume that \(e_0 \in S_m\) is the only block permutation \(e'\) for which some morphism \(r^J_I(A) \to \tau^{\dot e'}\) is nonzero, where \(r^J_I\) is `kpLeviJacquet σ D hn hIJ`. Suppose \(i_J(A)\) (induction from \(\widetilde M_J\) to the whole cover) has the profile \(e\) relative to \(\tau\). Then for \(i < j\) in `Fin m` whose blocks of the uniform shape lie in the same block of `kpRootShape (m * d) J`, \(e^{-1}(e_0(i)) < e^{-1}(e_0(j))\).

  The proof:
  1. Frobenius reciprocity gives a nonzero morphism \(i_J(A) \to i_I(\tau^{\dot e})\). The conjugate \(\tau^{\dot e}\) is irreducible and cuspidal (`isIrreducible_conjugationFunctor_obj_iff`, `IsKPStandardCuspidal.of_conjugate`).
  2. `exists_kpLeviJacquet_map_ne_zero_of_induced_map` (module `KPLeviInducedJacquetShuffle`, with `kpLeviCuspidalTheory`) gives a minimal double-coset representative \(w\) that maps the blocks of \(I\) into those of \(J\). It also gives a nonzero morphism from the Jacquet module of \(A\) along the conjugate root set of \(I\) by \(w\) to the conjugate of \(\tau^{\dot e}\) by the lift of \(w\).
  3. `kpUniformConjugateRoots_order` shows that this conjugate root set is \(I\) again. It also shows that the block map of \(w^{-1}\) preserves the order of the blocks of \(I\) inside each block of \(J\).
  4. `exists_kpUniformPermutationLift_inv_mul_mem` writes the lift of \(w\) as \(\dot e'\) times an element of \(\widetilde M_I\). The composition isomorphism turns the morphism into a nonzero morphism \(r^J_I(A) \to \tau^{\dot{(e e')}}\). The hypothesis gives \(e e' = e_0\).
  5. The block map of \(w^{-1}\) is \(e'\), read off from the membership of the lift of \(w\) in \(\dot e' \widetilde M_I\) with `CuspidalSupport.permutation_mem_levi_iff`. So \(e' = e^{-1} e_0\) preserves the order inside the blocks of \(J\).
