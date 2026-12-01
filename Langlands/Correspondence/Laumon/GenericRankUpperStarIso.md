# Generic ranks under pullback along an isomorphism

Module `Langlands.Correspondence.Laumon.GenericRankUpperStarIso`.

## Results

For an integral scheme `X`, `genericGeometricPoint X : Spec K(X)^alg ⟶ X` is the generic
geometric point (module `EulerPoincare`), with `K(X)^alg = AlgebraicClosure X.functionField`.

* `exists_genericGeometricPoint_comp_eq`: for an isomorphism `f : X ⟶ Y` of integral schemes there
  is an isomorphism `φ : Spec K(X)^alg ≅ Spec K(Y)^alg` with
  `genericGeometricPoint X ≫ f = φ.hom ≫ genericGeometricPoint Y`.
* `geometricStalkDimension_upperStar`: for `g : Y ⟶ Z`, an `ℓ`-adic sheaf `M` on `Z` and a point
  `s : Spec Ω ⟶ Y` with values in a field, the geometric stalk dimension of `g^*M` at `s` is that
  of `M` at `s ≫ g`.
* `finrank_genericStalk_upperStar_of_isIso`: for an isomorphism `f : X ⟶ Y` of integral schemes
  and an `ℓ`-adic sheaf `M` on `Y`, the generic stalks of `f^*M` and of `M` have the same
  dimension.
* `genericRank_upperStar_of_isIso`: let `k` be a field with `char k` a prime `≠ ℓ`. Let
  `f : X ⟶ Y` be a morphism of integral separated schemes locally of finite type and
  quasi-compact over `k` (objects of `Over (Spec k)`) whose underlying morphism of schemes is an
  isomorphism. Then `r(f^*K) = r(K)` for every `K` in `Dᵇc(Y)`, where `r = genericRank` is the
  alternating sum of the generic stalk dimensions of the cohomology sheaves and `f^*` is
  `boundedConstructibleUpperStar`.

The last statement is the invariance of the generic rank under an automorphism of the curve, used
for the reflection `x ↦ -x` of the affine line in G. Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), proof
of Proposition (2.3.1.1), pp. 158–159.

## Proofs

* `exists_genericGeometricPoint_comp_eq`: an isomorphism is an open immersion, so `f` maps the
  generic point `η_X` to `η_Y` (`genericPoint_eq_of_isOpenImmersion`). Let `ψ : K(Y) ≅ K(X)` be
  the specialization map `𝒪_{Y,η_Y} ⟶ 𝒪_{Y,f(η_X)}` along this equality, an isomorphism by
  `isIso_stalkSpecializes_of_eq` (module `CohomologySheafRestriction`), followed by the stalk map
  of `f` at `η_X`. Extend `ψ` to an isomorphism `σ : K(Y)^alg ≃ K(X)^alg` of algebraic closures
  (`IsAlgClosure.equivOfEquiv`) and take `φ = Spec σ`. The identity follows from
  `Scheme.SpecMap_stalkMap_fromSpecStalk`, `Scheme.SpecMap_stalkSpecializes_fromSpecStalk` and
  `σ ∘ algebraMap = algebraMap ∘ ψ` (`IsAlgClosure.equivOfEquiv_algebraMap`).
* `geometricStalkDimension_upperStar`: the isomorphism `(s ≫ g)^* ≅ s^* ∘ g^*`
  (`adicUpperStarComp`, weil-conjectures) on global sections.
* `finrank_genericStalk_upperStar_of_isIso`: the generic stalk dimension is the geometric stalk
  dimension at the generic geometric point. Apply `geometricStalkDimension_upperStar`, then
  `exists_genericGeometricPoint_comp_eq`, then `geometricStalkDimension_iso_comp` (module
  `StalkDimensionBaseChange`), which says that reparametrizing a point by an isomorphism of
  spectra of fields does not change the dimension.
* `genericRank_upperStar_of_isIso`: termwise in the finite sum. `curveCohomologySheafUpperStarIso`
  (module `CohomologySheafRestriction`) gives `𝓗ⁱ(f^*K) ≅ f^*𝓗ⁱ(K)`; isomorphic sheaves have
  generic stalks of the same dimension (`finrank_genericStalk_eq_of_iso`); then apply
  `finrank_genericStalk_upperStar_of_isIso`.
