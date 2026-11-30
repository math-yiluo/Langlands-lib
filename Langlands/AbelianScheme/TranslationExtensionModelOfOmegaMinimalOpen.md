# A model with the translation extension property from an open part of a weak Néron model

Module `Langlands.AbelianScheme.TranslationExtensionModelOfOmegaMinimalOpen`, namespace
`Langlands.AbelianScheme.OmegaMinimalOpen`.

The module proves the implication

```text
OmegaMinimalOpenStatement.{u} → TranslationExtensionModelStatement.{u}
```

(`translationExtensionModelStatement_of_omegaMinimalOpenStatement`). The open subscheme `U`
of the weak Néron model `W` provided by `Langlands.AbelianScheme.OmegaMinimalOpenStatement`,
viewed as an `R`-scheme through `U ⟶ W ⟶ Spec R`, is the model required by
`Langlands.AbelianScheme.TranslationExtensionModelStatement`. The module does not prove
`OmegaMinimalOpenStatement`; the theorem `Langlands.AbelianScheme.omegaMinimalOpen` of the
module `Langlands.AbelianScheme.OmegaMinimalOpenProof` does, and the module
`Langlands.AbelianScheme.TranslationExtensionModelProof` combines the two.

Throughout, `R` is a ring with an `R`-algebra `K` that is a field (a discrete valuation ring
with fraction field `K` where stated), `Spec K ⟶ Spec R` is
`NeronModelInfra.specGenericFibreInclusion R K`, and for a scheme `Y` over `Spec R` its
generic fibre `Y_K` is `(Over.pullback (Spec K ⟶ Spec R)).obj Y`.

## Declarations

- `specGenericFibreInclusion_base_ne_closedPoint R K x`: for a discrete valuation ring `R`
  with fraction field `K`, the image in `Spec R` of the point `x` of `Spec K` is not the
  closed point. The image is the prime `comap (R → K) ⊥ = ⊥`, since `R → K` is injective,
  and the maximal ideal of `R` is not `⊥` because `R` is not a field.
- `genericFibreInclusion R K W U`: for `W : Over (Spec R)` and an open subscheme
  `U : W.left.Opens`, the morphism `U_K ⟶ W_K` over `Spec K` induced by the inclusion
  `U ⟶ W`, where `U` is the `R`-scheme `Over.mk (U.ι ≫ W.hom)`. Its underlying morphism
  of schemes is `pullback.map … U.ι (𝟙 _) (𝟙 _)`.
- `genericFibreInclusion_left_fst`, `genericFibreInclusion_left_snd`: its composites with
  the two projections of `W_K = W ×_R Spec K` (simp lemmas, with `reassoc` forms).
- An instance: the underlying morphism of schemes of `genericFibreInclusion R K W U` is an
  open immersion (a `pullback.map` of open immersions).
- `isIso_genericFibreInclusion R K W U hU`: if `R` is a discrete valuation ring with
  fraction field `K` and every point of `W` that does not lie over the closed point of
  `Spec R` lies in `U`, then `genericFibreInclusion R K W U` is an isomorphism. Its
  underlying morphism is an open immersion, and it is surjective: a point `x` of `W_K` maps
  to a point of `W` over the image of a point of `Spec K`, which is not the closed point,
  so this point lies in `U`, and Mathlib's `Scheme.Pullback.range_map` puts `x` in the
  range. Mathlib's `isIso_iff_isOpenImmersion_and_surjective` and reflection of isomorphisms
  by `Over.forget` finish the proof.
- `translationGeneric R K B W U e z a`: for an abelian variety `B` over `K`, an isomorphism
  `e : B.X ≅ W_K`, a morphism `z : Z ⟶ Spec R` and `a : Z_K ⟶ B` over `Spec K`, the morphism
  `(Z ×_R U)_K ⟶ W_K` over `Spec K` given by `(z, x) ↦ e (a(z) · e⁻¹(x))`, as a
  `SchemeHomOver` of the structure morphisms to `Spec K`. Its two factors are
  `(Z ×_R U)_K ⟶ Z_K ⟶ B`, induced by the first projection `Z ×_R U ⟶ Z` and followed by
  `a`, and `(Z ×_R U)_K ⟶ W_K ⟶ B`, induced by the second projection `Z ×_R U ⟶ U` composed
  with the inclusion `U ⟶ W` and followed by `e.inv`; their product is formed with
  `μ[B.X]` in the category of schemes over `Spec K`.
- `testPoint_of_genericFibreRestrict R K B W U e z a V v h`: let `V` be an open subscheme of
  `Z ×_R U` and `v : V ⟶ W` a morphism over `Spec R` whose restriction to the generic fibre
  (`NeronModelInfra.genericFibreRestrict`) equals the restriction of `translationGeneric`
  to `V_K`, the equation produced by `Langlands.AbelianScheme.WeakNeronMappingProperty`.
  Then `v` satisfies the generic formula on `S`-valued points over `Spec K` in the form used
  by `OmegaMinimalOpenStatement` and `TranslationExtensionProperty`: for `k : S ⟶ Spec K`
  and `p : S ⟶ V` over `Spec R`, `p ≫ v` is the product of the `S`-valued points of `B`
  defined by `p`, followed by `e` and the projection `W_K ⟶ W`. The proof factors `p`
  through `V_K` by `pullback.lift p k`, rewrites `p ≫ v` with
  `genericFibreRestrict_coe_comp_fst` and the hypothesis, and identifies the two factors of
  the product by comparing projections.
- `flat_of_comp_isOpenImmersion f g h`: if `g` is an open immersion and `f ≫ g` is flat,
  then `f` is flat. This is Mathlib's `MorphismProperty.of_postcomp` for `Flat` and
  `IsOpenImmersion`; the instance
  `instHasOfPostcompPropertySchemeIsOpenImmersionOfIsStableUnderBaseChange` is supplied
  explicitly, because instance search does not find it for `@Flat`.
- `inv_genericFibreInclusion_left_fst R K W U`: when `genericFibreInclusion R K W U`
  is an isomorphism, its inverse followed by the projection `U_K ⟶ U` and the inclusion
  `U ⟶ W` is the projection `W_K ⟶ W`.
- `translation_transport R K B W U e₀ A Q`: for the isomorphism
  `e := e₀ ≪≫ (asIso (genericFibreInclusion R K W U)).symm : B.X ≅ U_K` and morphisms
  `A : Y ⟶ B.X`, `Q : Y ⟶ U_K` over `Spec K`, the point `e (A · e⁻¹ Q)`, followed by
  `U_K ⟶ U ⟶ W`, equals `e₀ (A · e₀⁻¹ (Q ≫ genericFibreInclusion))` followed by
  `W_K ⟶ W`. It follows from `inv_genericFibreInclusion_left_fst`.
- `translationExtensionModelStatement_of_omegaMinimalOpenStatement H`: the implication
  displayed above.

## Proof of `translationExtensionModelStatement_of_omegaMinimalOpenStatement`

Let `R`, `K`, `B` and `W` satisfy the hypotheses of `TranslationExtensionModelStatement`,
choose an isomorphism `e₀ : B.X ≅ W_K`, and let `U` be the open subscheme of `W` given by
`H` for `e₀`, with conditions 1–3 of `OmegaMinimalOpenStatement`. Put
`X := Over.mk (U.ι ≫ W.hom)`. By condition 1 and `isIso_genericFibreInclusion`, the
morphism `genericFibreInclusion R K W U : X_K ⟶ W_K` is an isomorphism, and
`e := e₀ ≪≫ (asIso (genericFibreInclusion R K W U)).symm : B.X ≅ X_K`.

1. *Smooth, separated, locally of finite type.* `U.ι` is an open immersion, so `U.ι ≫ W.hom`
   inherits these properties from `W.hom`.
2. *Quasi-compact.* `W` is locally of finite type over the noetherian scheme `Spec R`, hence
   locally noetherian (Mathlib's `LocallyOfFiniteType.isLocallyNoetherian`); then the open
   immersion `U.ι` is quasi-compact, and so is `U.ι ≫ W.hom`.
3. *Surjective.* The closed point of `Spec R` is the image of the point of `U` provided by
   condition 2. Any other point of `Spec R` is the image of a point `x` of `Spec K`
   (`WeakNeronLifting.mem_range_of_ne_closedPoint`, module
   `Langlands.AbelianScheme.WeakNeronMappingPropertyOfLifting`). The unit section
   `η[B.X] ≫ e₀.hom` is a section of `W_K ⟶ Spec K`; the image in `W` of its value at `x`
   lies over the image of `x`, which is not the closed point
   (`specGenericFibreInclusion_base_ne_closedPoint`), so it lies in `U` by condition 1.
4. *Translation extension property.* Let `z : Z ⟶ Spec R` be smooth and `a : Z_K ⟶ B`.
   The composite `Z ×_R X ⟶ Z ⟶ Spec R` is smooth, so the weak Néron mapping property of
   `W`, applied to it and to `translationGeneric R K B W U e₀ z a`, gives an open
   subscheme `V` of `Z ×_R X` containing the generic fibre and meeting every irreducible
   component of the closed fibre, and a morphism `v : V ⟶ W` over `Spec R` whose generic
   fibre is the restriction of `translationGeneric`. By
   `testPoint_of_genericFibreRestrict`, `v` satisfies the generic formula of condition 3,
   and condition 3 shows that `v` takes every point of `V` into `U` and that
   `(pr₁, v) : V ⟶ Z ×_R W` is flat.
   - Since the range of `v` lies in the range of `U.ι`, Mathlib's `IsOpenImmersion.lift`
     gives `t₁ : V ⟶ U` with `t₁ ≫ U.ι = v`; it is a morphism over `Spec R`, because `v` is.
     This `t₁` is the required extension `t`, defined on `V`, so the two conditions on `V`
     are those given by the weak Néron mapping property.
   - *Flatness.* The morphism `m : Z ×_R X ⟶ Z ×_R W` induced by `U.ι` is an open immersion,
     and `(pr₁, t₁) ≫ m = (pr₁, v)` (compare projections). So `(pr₁, t₁)` is flat by
     `flat_of_comp_isOpenImmersion`.
   - *Generic formula.* For `k : S ⟶ Spec K` and `p : S ⟶ V` over `Spec R`, it suffices to
     prove the equality after composing with the monomorphism `U.ι`. Then `p ≫ t₁ ≫ U.ι` is
     `p ≫ v`, which the generic formula for `v` computes in terms of `e₀`, and
     `translation_transport` rewrites the formula required for `t₁`, stated with `e`, into
     the same expression; the remaining factor is identified by comparing projections.

## Provenance

The statement is Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §4.3,
Proposition 4 (printed pp. 106–107; literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`; printed page `p` is PDF page `p + 7`), in
the relative form needed later in §4.3. BLR construct the model by gluing representatives
of the `ω`-minimal models along their generic fibres, after shrinking their special fibres
so that the glued scheme is separated, and prove Proposition 4 (iii) with the weak Néron
property and Lemma 1. The model here is different: it is the open subscheme `U` of the
given weak Néron model `W` supplied by `OmegaMinimalOpenStatement`, which is separated
because `W` is (its intended choice, the `ω`-minimal part of `W`, is described on the page
of that statement). Condition 3 of `OmegaMinimalOpenStatement` is the analogue of
Proposition 4 (iii) together with the use of Lemma 1 in its proof; this module takes it as
hypothesis. The Lean proof above derives the extensions themselves, on open subschemes
containing the generic fibre and meeting every component of the closed fibre, from the weak
Néron mapping property of `W`, and checks the remaining properties of `U` directly.
