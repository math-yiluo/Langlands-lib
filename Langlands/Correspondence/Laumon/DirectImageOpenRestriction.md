# Restricting a direct image to an open

Module `Langlands.Correspondence.Laumon.DirectImageOpenRestriction`, namespace
`Langlands.Henniart.Laumon`. Let `k₀` be a finite field and `l` a prime invertible in `k₀`. For
Weil sheaves (`WeilSheaf k₀ l`) and quasi-compact open immersions `j : U ⟶ C` of schemes over
`k₀`, this module proves that the direct image `j_*` commutes with restriction to an open of `C`.
It deduces that `j_* F` is lisse on an open `W ⊂ C` containing `U` densely, provided `W` is
smooth of relative dimension one over `k₀` and `F` is the restriction of a lisse Weil sheaf on
`W`. These are standard facts on `ℓ`-adic sheaves (base change for an open immersion); here they are
proved for weil-conjectures' Weil sheaves.

The two comparisons live in different categories. For a factorization through an open, the
isomorphism is one of underlying pro-étale Weil sheaves (`WeilSheaf.obj`). For a cartesian
square, it is one of underlying `ℓ`-adic sheaves on the geometric fibre (`.obj.carrier`), the base
change map of the square base-changed to `k̄`. Lissity of a Weil sheaf is a property of its
underlying `ℓ`-adic sheaf, so it transfers along either:

- `isLisse_of_obj_iso`: a Weil sheaf whose underlying pro-étale Weil sheaf is isomorphic to that
  of a lisse Weil sheaf is lisse.

## Factorization through an open

Let `j = φ ≫ ψ` with `j : U ⟶ C` and `φ : U ⟶ W` quasi-compact open immersions and `ψ : W ⟶ C` an
open immersion, all over `k₀`, with `C` and `W` locally of finite type over `k₀`.

- `nonempty_proEtale_upperStar_lowerStar_iso_of_comp_eq`: on pro-étale Weil sheaves,
  `ψ^* j_* F ≅ φ_* F`. Indeed `j_* ≅ ψ_* φ_*` (`ProEtaleWeilSheaf.lowerStarCongr`,
  `ProEtaleWeilSheaf.lowerStarCompIso`) and `ψ^* ψ_* ≅ 𝟭` for the open immersion `ψ`
  (`ProEtaleWeilSheaf.lowerStarCompUpperStarIso`).
- `nonempty_upperStar_directImage_obj_iso_of_comp_eq`: the same for Weil sheaves, on underlying
  pro-étale Weil sheaves; both sides unfold definitionally to the previous ones.
- `isLisse_upperStar_directImage_of_iso`: if moreover `W` is smooth of relative dimension one over
  `k₀`, `φ` has dense image and `F ≅ φ^* G` for a lisse Weil sheaf `G` on `W`, then `ψ^* j_* F` is
  lisse. It is `φ_* F ≅ φ_* φ^* G`, and `φ_* φ^* G ≅ G` for lisse `G`
  (weil-conjectures' `WeilSheaf.IsLisse.nonempty_iso_directImage_upperStar`).
- `exists_isLisse_upperStar_directImage_of_factorization`: the existential form used later. Under
  the hypotheses of the previous item, if `x ∈ C` lies in the image of `ψ` and every point of the
  image of `ψ` lies in the image of `j` or equals `x`, then there are a scheme `W'` over `k₀` and
  an open immersion `ι : W' ⟶ C` over `k₀` with the same two properties such that `ι^* j_* F` is
  lisse (take `ι = ψ`).

## Cartesian squares

Let `j' ≫ ι = ι' ≫ j` be a cartesian square of schemes over `k₀` with `j : U ⟶ C` and
`j' : U' ⟶ X'` quasi-compact open immersions and `ι : X' ⟶ C`, `ι' : U' ⟶ U` open immersions,
with `C` and `X'` locally of finite type over `k₀`.

- `upperStarDirectImageCarrierIsoOfIsPullback`: the underlying sheaves of `ι^* j_* F` and
  `j'_* ι'^* F` are isomorphic. The base change of the square to `k̄` is cartesian
  (`Scheme.Hom.isPullback_geometricFiberMap_of_isPullback`), and the isomorphism is its base
  change map (`ProEtale.adicBaseChangeMap`, invertible by
  `ProEtale.isIso_adicBaseChangeMap_of_isPullback`).
- `isLisse_upperStar_comp_directImage_of_isPullback`: for a morphism `w : W ⟶ X'` over `k₀`, if
  `w^* j'_* ι'^* F` is lisse then so is `(w ≫ ι)^* j_* F`. Pulling back the previous isomorphism
  along `w` shows that `w^* ι^* j_* F` is lisse, and `(w ≫ ι)^* ≅ w^* ι^*`
  (`WeilSheaf.nonempty_iso_upperStar_obj_upperStar_obj`).
