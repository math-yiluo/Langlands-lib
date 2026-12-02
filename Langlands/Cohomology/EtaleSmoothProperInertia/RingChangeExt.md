# Inverse image on `Ext` groups of étale sheaves of modules and of abelian sheaves

The module `Langlands.Cohomology.EtaleSmoothProperInertia.RingChangeExt` shows
that, for étale sheaves in the weil-conjectures convention (values in
`ModuleCat.{u + 1} Λ`), bijectivity of pullback on `Ext` groups does not depend
on the coefficient ring. It may be tested on the underlying abelian sheaves. It
is internal and asserts no result from the literature.

Notation: `h : X' ⟶ X` is a morphism of schemes, `Λ_X` the constant sheaf
`Sheaf.constantRing`, `ℤ_X` the constant abelian sheaf `Sheaf.constantInt`, and
`u : ℤ_X ⟶ Λ_X` the class of `1` (`Sheaf.constantIntToRing`). Forgetting module
structures is `Etale.sheafForget₂ Λ`, and `Etale.upperStarForget₂ Λ h` compares
it with pullback.

## Results

- `bijective_comp_forget₂_map_upperStar`: for every sheaf `T` of `Λ`-modules on
  `X'`, the map `Hom(h^* Λ_X, T) ⟶ Hom(h^* ℤ_X, T)` is bijective. It sends `f` to
  `h^*(u)`, followed by the comparison with the underlying abelian sheaf and the
  underlying morphism of `f`. Proof: through the adjunctions `h^* ⊣ h_*` for
  `Λ`-modules and for abelian sheaves, the map is conjugate to
  `Hom(Λ_X, h_* T) ⟶ Hom(ℤ_X, h_* T)`, `g ↦ u ≫ g`
  (`Etale.unit_comp_lowerStar_map_upperStarForget₂Comparison`). That map is
  bijective by weil-conjectures' `Sheaf.bijective_comp_forget₂_map`: a morphism
  out of `Λ_X` is determined by the image of `1`.
- `bijective_mapExtComp_upperStar_constantIntToRing`: for `X'` quasi-compact and
  quasi-separated, the same map is bijective on every `Ext^n(h^* Λ_X, F)`. This
  is weil-conjectures' `Functor.bijective_mapExtComp` applied to the forgetful
  functor. Degree `0` is the previous result. In higher degrees,
  `Ext^q(ℤ_{X'}, I) = H^q(X'_ét, I)` vanishes for the underlying abelian sheaf of
  an injective sheaf of modules
  (`Etale.subsingleton_H_succ_sheafForget₂_obj_of_injective`), and
  `h^* ℤ_X ≅ ℤ_{X'}` (`Scheme.upperStarConstantSheafIso`).
- `bijective_mapExactFunctor_upperStar_iff_forget₂`: for `X` and `X'`
  quasi-compact and quasi-separated and `F` a sheaf of `Λ`-modules on `X_ét`,
  pullback along `h` is bijective on `Ext^n(Λ_X, F)` exactly when it is
  bijective on `Ext^n(ℤ_X, F)` for the underlying abelian sheaf. This is
  `bijective_mapExactFunctor_iff_of_comm` of
  [ExtMapTransfer](../../CategoryTheory/ExtMapTransfer.md) for the square
  formed by the two pullbacks and the two forgetful functors. Its first
  hypothesis is weil-conjectures' `Etale.bijective_mapExtComp_constantIntToRing`
  on `X`, its second the previous result on `X'`.
