# Extending coefficient transitions along morphisms of trait models

A transition between generic coefficient diagrams extends uniquely to the
models when the target model is smooth over a discrete valuation ring and its
coefficients are finite locally constant.

## Setting

Let `g₁ : U₁ ⟶ X₁`, `g₂ : U₂ ⟶ X₂`, `k : U₁ ⟶ U₂` and `A : X₁ ⟶ X₂` be
morphisms of schemes with `g₁ ≫ A = k ≫ g₂`, and let `R` be a commutative ring.
Let `𝓜₁ : J ⥤ ModuleSheaf X₁ R` and `𝓜₂ : J ⥤ ModuleSheaf X₂ R` be diagrams of
étale sheaves of `R`-modules, let `D₁`, `D₂` be diagrams on `U₁`, `U₂`, and fix
isomorphisms `e₁ : 𝓜₁ ⋙ g₁^* ≅ D₁` and `e₂ : 𝓜₂ ⋙ g₂^* ≅ D₂`. A transition
of generic coefficients is a natural transformation `τ : D₂ ⋙ k^* ⟶ D₁`.

`modelGenericTransition` is, at each index `r`, the composite

`g₁^* A^* 𝓜₂(r) ≅ (k ≫ g₂)^* 𝓜₂(r) ≅ k^* g₂^* 𝓜₂(r) ⟶ k^* D₂(r) ⟶ D₁(r) ≅ g₁^* 𝓜₁(r)`

of the two inverse-image comparisons `projectionInverseImageIso` attached to
`g₁ ≫ A = k ≫ g₂` and to `k ≫ g₂`, then `k^*` of `e₂`, then `τ`, then the
inverse of `e₁`. `modelGenericTransition_naturality` proves that these maps
are natural in `r`; each step of the composite is natural.

## Extension over a smooth trait

Now let `O` be a discrete valuation ring with fraction field `K`, let
`f₁ : X₁ ⟶ Spec O` be smooth, and let `g₁` and `p₁ : U₁ ⟶ Spec K` exhibit
`U₁` as the pullback of `f₁` along `Spec K ⟶ Spec O`. Assume that every
`𝓜₁(r)` is a finite locally constant étale sheaf. No hypothesis is placed on
`X₂`, `𝓜₂`, `U₂` or `k` beyond the commuting square.

For such `X₁`, the theorem `inverseImage_map_bijective_of_smoothTrait` of
`HarrisKottwitzCoefficientExtension` shows that pullback to the generic fibre
is a bijection from maps `F ⟶ 𝓜₁(r)` on `X₁` to maps `g₁^* F ⟶ g₁^* 𝓜₁(r)`
on `U₁`, for every sheaf `F`.

- `modelCoefficientTransition` is the natural transformation
  `𝓜₂ ⋙ A^* ⟶ 𝓜₁` whose component at `r` is the unique map
  `A^* 𝓜₂(r) ⟶ 𝓜₁(r)` with generic restriction `modelGenericTransition` at
  `r`. Naturality holds because the two sides of each naturality square have
  equal generic restrictions, by `modelGenericTransition_naturality`, and
  generic restriction is injective on maps into `𝓜₁(s)`.
- `inverseImage_modelCoefficientTransition_app` states that the generic
  restriction of the component at `r` is `modelGenericTransition` at `r`.
- `modelCoefficientTransition_unique` states that any natural transformation
  `𝓜₂ ⋙ A^* ⟶ 𝓜₁` with these generic restrictions equals
  `modelCoefficientTransition`.

The construction is derived: it combines the generic-fibre bijection with
naturality of the inverse-image comparisons. Its intended use is to extend the
coefficient maps attached to the transition morphisms of a tower of generic
fibres to morphisms between their models over the ring of integers at a finite
place.
