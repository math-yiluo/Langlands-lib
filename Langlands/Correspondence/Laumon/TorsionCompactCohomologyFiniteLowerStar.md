# Compactly supported cohomology of a finite direct image

Module `Langlands.Correspondence.Laumon.TorsionCompactCohomologyFiniteLowerStar`.

## Statement proved

`Langlands.Henniart.Laumon.TorsionCompactCohomologyFiniteLowerStarStatement` (module
`Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction`), proved by the theorem
`Langlands.Henniart.Laumon.torsionCompactCohomologyFiniteLowerStar`.

Let `k` be a field, `a : S ⟶ Spec k` and `b : T ⟶ Spec k` quasi-compact morphisms admitting
compactifications (`HasCompactification`), `g : T ⟶ S` a finite morphism with `g ≫ a = b`, and
`Λ` a finite field with `ringChar Λ ≠ ringChar k`. For every étale sheaf `G` of `Λ`-modules on `T`
and every `i : ℤ` there is an isomorphism of `Λ`-modules

`H^i_c(S_k̄, g_* G) ≅ H^i_c(T_k̄, G)`,

where `H^i_c(Y_k̄, F)` is `torsionCompactCohomology` (module
`Langlands.Correspondence.Laumon.EulerPoincare`): the `i`-th compactly supported étale cohomology of
the pullback of `F` to the geometric fibre `Y_k̄ = Y ×_k k̄`, along its structure morphism to
`Spec k̄`.

This is the step of Raynaud's proof of Lemme 1 (M. Raynaud, *Caractéristique d'Euler-Poincaré
d'un faisceau et cohomologie des variétés abéliennes*, Séminaire Bourbaki 286, 1965, §4) where the
Leray spectral sequence of the finite morphism `f` degenerates, so that the cohomology of `G` and
of `f_* G` agree. The proof does not use the hypothesis `ringChar Λ ≠ ringChar k`; it only needs
`Λ` to be finite, which the composition isomorphism for `R(-)_!` requires.

## Proof

Write `p_S : S_k̄ ⟶ S`, `p_T : T_k̄ ⟶ T` for the projections
(`Scheme.Hom.geometricFiberProj`), `a_k̄ : S_k̄ ⟶ Spec k̄`, `b_k̄ : T_k̄ ⟶ Spec k̄` for the structure
morphisms (`Scheme.Hom.geometricFiberToAlgebraicClosure`) and `g_k̄ : T_k̄ ⟶ S_k̄` for the base
change of `g` (`Scheme.Hom.geometricFiberMap g hw`). By definition
`H^i_c(S_k̄, g_* G) = H^i(RΓ(Spec k̄, R(a_k̄)_! (p_S^* g_* G)[0]))` and
`H^i_c(T_k̄, G) = H^i(RΓ(Spec k̄, R(b_k̄)_! (p_T^* G)[0]))`, so it suffices to give an isomorphism
`R(a_k̄)_! (p_S^* g_* G)[0] ≅ R(b_k̄)_! (p_T^* G)[0]` in the derived category of étale sheaves on
`Spec k̄` and apply `AlgebraicGeometry.Etale.cohomology` to it. With `H = p_T^* G`:

1. **Finite base change.** The square formed by `g_k̄`, `p_T`, `p_S`, `g` is cartesian
   (`Scheme.Hom.isPullback_geometricFiberMap`), and for a finite morphism the base change map
   `p_S^* g_* G ⟶ g_k̄* p_T^* G` is an isomorphism
   (`AlgebraicGeometry.Etale.isIso_baseChangeMap_of_isFinite`).
2. **Exactness of `g_k̄*`.** The base change `g_k̄` is finite
   (`Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange`). The derived functor of the exact
   functor `g_k̄*` is `g_k̄*` applied to complexes
   (`AlgebraicGeometry.Etale.rightDerivedFunctorLowerStarIsoMapDerivedCategory`), and on a sheaf in
   degree `0` this is `(g_k̄* H)[0]` (`Functor.mapDerivedCategorySingleFunctor`).
3. **`Rg_! = Rg_*` for proper `g`.** The finite morphism `g_k̄` is proper, so
   `R(g_k̄)_! ≅ R(g_k̄)_*` (`AlgebraicGeometry.Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar`).
4. **Composition.** Since `g_k̄ ≫ a_k̄ = b_k̄`
   (`Scheme.Hom.geometricFiberMap_comp_geometricFiberToAlgebraicClosure`) and `b_k̄` is
   quasi-compact, `R(b_k̄)_! ≅ R(g_k̄)_! ⋙ R(a_k̄)_!`
   (`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIsoOfEq`).

Altogether
`R(a_k̄)_! (p_S^* g_* G)[0] ≅ R(a_k̄)_! (g_k̄* H)[0] ≅ R(a_k̄)_! R(g_k̄)_! H[0] ≅ R(b_k̄)_! H[0]`.

The six-functor constructions on étale sheaves of `ModuleCat Λ` are built over the derived
categories given by `HasDerivedCategory.ofIsGrothendieckAbelian`. The module removes the instance
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` locally, since instance search would
otherwise use it for the intermediate derived categories, with morphisms in a larger universe,
and the isomorphisms would not compose.
