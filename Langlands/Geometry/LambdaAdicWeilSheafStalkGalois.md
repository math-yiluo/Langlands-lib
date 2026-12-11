# The trivialization of the absolute Frobenius at a geometric point

The module `Langlands.Geometry.LambdaAdicWeilSheafStalkGalois` compares, at a geometric point
fixed by a Frobenius lift, the package's trivialization of the pullback along the absolute
Frobenius with its trivialization of the pullback along an automorphism of the spectrum of a
separably closed field. It is used by `Langlands.Geometry.LambdaAdicWeilSheafStalkFrobenius`.

## Setting

`Λ` is a commutative ring object in condensed abelian groups, and `x^*` the pullback of module
objects over `Λ` (`CondensedRing.upperStar`), with composition isomorphisms
`(a ≫ b)^* ≅ b^* ⋙ a^*` (`upperStarComp`). For a scheme `Y` of characteristic `p`, `F_Y` is its
absolute `pⁿ`-power Frobenius and `κ_Y : F_Y^* ≅ 𝟭` the package's trivialization
(`upperStarIterateFrobeniusIso`). For a separably closed field `Ω` and an endomorphism `σ` of
`Spec Ω`, `τ : σ^* ≅ 𝟭` is the package's `upperStarIsoIdOfIsSepClosed`.

## Results

- `upperStarComp_frobenius_eq_galois`: let `x : S ⟶ Y` with `x ≫ F_Y = F_S ≫ x`, let
  trivializations `κ_Y`, `κ_S` be compatible with `x^*`, and let `σ` satisfy `F_S ≫ σ = 𝟙` with
  `τ : σ^* ≅ 𝟭` inverse to `κ_S` along this equation. Then
  `x^* = (x ≫ F_Y ≫ Fr)^* ≅ ⋯ ≅ Fr^* ⋙ x^*` through `κ_Y` agrees with `τ⁻¹` followed by
  `σ^* x^* ≅ (σ ≫ x)^*` and the identification with `(x ≫ Fr)^*`, at a point with
  `x ≫ Fr = σ ≫ x`.
- `fixedPoint_frobeniusPullback`: with `Fj = F_Y ≫ Fr`, a point `y : Spec Ω ⟶ Y` with
  `y = y ≫ Fj` and `y ≫ Fr = σ ≫ y`, and `F_Ω ≫ σ = 𝟙`: the identification
  `y^* M = (y ≫ Fj)^* M`, the composition isomorphism `(y ≫ Fj)^* M ≅ y^* Fj^* M` and `y^*` of
  `Fj^* = (F_Y ≫ Fr)^* ≅ Fr^* ⋙ F_Y^* ≅ Fr^*` (by `κ_Y`) is
  `τ⁻¹`, `σ^* y^* M ≅ (σ ≫ y)^* M = (y ≫ Fr)^* M ≅ y^* Fr^* M`. The package supplies the
  compatibilities (`Scheme.comp_iterateFrobenius`,
  `upperStarComp_hom_comp_whiskerRight_upperStarIterateFrobeniusIso_hom`,
  `upperStarIterateFrobeniusIso_comp_upperStarIsoIdOfIsSepClosed`).
- `fixedPoint_frobeniusPullback_of_eq`: the same for an isomorphism `φ : Fj^* ≅ Fr^*` with an
  equation `φ = (that composite)` at the level of isomorphisms.
- Transport lemmas for `upperStarComp` along equalities of morphisms
  (`eqToHom_comp_upperStarComp_hom_app`, `eqToHom_comp_upperStarComp_inv_app`,
  `upperStarComp_hom_app_comp_map_eqToHom`,
  `eqToHom_comp_upperStarComp_hom_app_comp_map_upperStarCongr`) and the components of the
  composite (`upperStarCongr_trans_upperStarComp_trans_hom_app`).
- `isOfCharacteristic_specAlgebraicClosure`: `char k = 0` in the global sections of `Spec k̄`.
- `iterateFrobenius_comp_specGeometricFrobenius_pow`: for a finite field `k`, the absolute
  `|k|ʲ`-power Frobenius of `Spec k̄` followed by `σʲ` (`σ = specGeometricFrobenius k`) is the
  identity. The case `j = 1` is the package's `specGeometricFrobenius_inv_eq_iterateFrobenius`;
  induction on `j` uses `Scheme.iterateFrobenius_add`.

## Implementation notes

The monoidal structure `GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall` (with
its braiding) on condensed abelian groups is a local instance of high priority, so that the
binders `[MonObj Λ]` refer to the monoidal structure of the package's signatures.
