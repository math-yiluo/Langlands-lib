# Local maps into relative Weil groups in a tower

The module `Langlands.ClassFieldTheory.Global.RelativeWeilLocalTower` proves the
proposition
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.LocalRelativeWeilMapTowerStatement.{u}`
(module `Langlands.ClassFieldTheory.Global.RelativeWeilLocalTowerStatement`) as the theorem
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localRelativeWeilMapTower`, at an
arbitrary universe `u`. The theorem uses only the hypotheses of the published statement
and adds none. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## The statement

Let `c` be a class family with `h : FundamentalClass.Restriction c`, let `F ⊆ K ⊆ E` be
number fields with `E/F` Galois, and let `v`, `w`, `t` be finite places of `F`, `K`, `E`
with `t | w | v`. Let `e` be a reciprocity candidate for `E_t` packaged over the residue
prime of `v` (`towerPadicField v t`), and `e'` one packaged over the residue prime of `w`
(`towerPadicField w t`). If `ι : W_{F_v} →ₜ* W_{E/F}` satisfies
`IsLocalRelativeWeilMap v t e ι` and `e'` satisfies the geometric normalization
`GeometricWeilReciprocityRelation`, then there are `s : RelativeWeilGroup c F E` and a
continuous homomorphism `ψ : W_{K_w} →ₜ* RelativeWeilGroup c K E` with
`IsLocalRelativeWeilMap w t e' ψ` and, for every `g` in the local Weil group of
`padicField w`,

`restrictionInclusion c F E K h (ψ g) = s * ι (completionWeilMap v w g') * s⁻¹`,

where `g' = (padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm g`. The three conditions
of `IsLocalRelativeWeilMap` are explained in the Markdown of
`Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap`: the geometric normalization of the
candidate, the Galois condition through `completionClosureEmbedding`, and the reciprocity
condition on the Weil group of the top completion.

## Idea of the proof

Each completion carries its own algebraic closure. The embedding `E_t → \bar{F_v}`
(`completionClosureEmbedding v t`) and the embedding `E_t → \bar{K_w} ≅ \bar{F_v}` through
the closure isomorphism along `F_v → K_w` differ by an element `κ` of `Gal(\bar{F_v}/F_v)`.
Let `τ ∈ Gal(E/F)` be the image of `κ` and choose `s₀ ∈ W_{E/F}` over `τ`. The witness of
the statement is `s = s₀⁻¹`. Conjugation by `s₀⁻¹`, that is `x ↦ s₀⁻¹ * x * s₀`, sends `ι`
on the image of `W_{K_w}` into the image of `W_{E/K}`; this defines `ψ`. Of the three
conditions of `IsLocalRelativeWeilMap w t e' ψ`, the geometric normalization of `e'` is a
hypothesis of the statement and is used as given. The proof verifies the other two, the
Galois condition and the reciprocity condition. Both hold because the effect of `κ` on
Weil groups, on reciprocity units and on idele classes is the same conjugation.

Throughout, `j_v = closurePlaceEmbedding v t : E → \bar{F_v}` and
`j_w = closurePlaceEmbedding w t : E → \bar{K_w}` are the embeddings through `E_t`
(module `Langlands.ClassFieldTheory.Global.RelativeWeilLocalCosets`), and
`λ = extensionClosureLift (padicField v) (towerPadicField v w) (completionPadicAlgHom v w)`
is the closure isomorphism `\bar{F_v} → \bar{K_w}` along `F_v → K_w`.

## Section `PrimeTransport`

The packages `towerPadicField v w` and `padicField w` have the same carrier `K_w` and are
indexed by the equal primes `residuePrime v` and `residuePrime w`. For `hv : residuePrime v = p`:

- `completionPadicAlgHomAt v w hv` is the completion embedding `F_v → K_w` as a map of
  `ℚ_p`-algebras for the packages indexed by `p`; `completionPadicAlgHomAt_apply` says that
  its underlying map is `FiniteExtension.completionMap v w`. Both are proved by
  substituting `p`.
- `localProjection_padicFieldAtWeilEquiv`: the Galois projection of the local Weil group is
  unchanged by `padicFieldAtWeilEquiv`.
- The private lemmas `extensionClosureEquiv_completionPadicAlgHomAt` and
  `completionWeilMap_padicFieldAtWeilEquiv` say that the closure isomorphism and the local
  Weil map along `completionPadicAlgHomAt` are those along `completionPadicAlgHom`, up to
  prime transport. Substituting `p` makes the transport `padicFieldAtWeilEquiv v hv` on the
  `v` side the identity, and the closure statement holds by `rfl`. In the Weil-map
  equality the `w` side carries the transport `padicFieldAtWeilEquiv w (residuePrime_eq v w)`
  and its inverse; they cancel by `ContinuousMulEquiv.symm_apply_apply`.

## Section `ReciprocityTransport`

`reciprocityUnits_padicFieldAtWeilEquiv`: two geometric reciprocity candidates for the same
completion, packaged over equal primes `p` and `q`, give the same reciprocity units after
prime transport of the Weil group. After substituting `p` and `q`, this is the published
uniqueness theorem `Langlands.LocalClassField.geometricWeilReciprocityUniqueness`
(module `Langlands.ClassFieldTheory.Local.WeilReciprocityUniquenessProof`).

## Section `Tower`

1. `completionPadicAlgHomAt_comp`: the composite `F_v → K_w → E_t` of completion embeddings
   is `completionPadicAlgHom v t`, by the published `CompletionTower.completionMap_comp`.
2. `completionTowerCorrection` is `κ`, defined as the published
   `FiniteGaloisTower.towerCorrection` (module `Langlands.Weil.Local.FiniteGaloisTower`) for
   the packages `padicField v`, `towerPadicField v w`, `towerPadicField v t` and the two
   completion embeddings. It is the element of `Gal(\bar{F_v}/F_v)` with
   "composite closure isomorphism ∘ κ = direct closure isomorphism".
3. `extensionClosureLift_completionTowerCorrection`: for `x ∈ E_t`,
   `λ (κ (completionClosureEmbedding v t x)) = completionClosureEmbedding w t x`. After the
   injective closure isomorphism `\bar{K_w} → \bar{E_t}` is applied, the left side becomes
   the composite closure isomorphism applied to `κ(...)`. The published
   `FiniteGaloisTower.compositeClosureEquiv_towerCorrection` and step 1 turn it into the
   direct closure isomorphism, and `extensionClosureEquiv_completionPadicAlgHomAt` removes
   prime transport on the right side. Both sides are then the structure map of `x` into
   `\bar{E_t}`, by `extensionClosureLift_fieldEmbedding` applied over `F_v` and over `K_w`.
4. `towerWeilEquiv` is prime transport `W(towerPadicField v t) ≃ W(towerPadicField w t)`.
   `completionWeilMap_tower`: the composite `W_{E_t} → W_{K_w} → W_{F_v}` (with prime
   transport in the middle) is `galoisConjugationWeil (padicField v) κ` applied after
   `completionWeilMap v t`. This is the published `FiniteGaloisTower.extensionWeilMap_comp`
   together with step 1 and `completionWeilMap_padicFieldAtWeilEquiv`.
5. `reciprocityUnits_towerWeilEquiv`: `e` and `e'` give the same units under
   `towerWeilEquiv`, by the `ReciprocityTransport` lemma.
6. Assume now `[IsGalois F E]`. `isGalois_completionExtension` is the published
   `isGalois_adicCompletion v t`. `completionTowerRestriction` is the image of `κ` in
   `Gal(E_t/F_v)` under the published `finiteGaloisRestriction`, and `completionTowerAut`
   is its image `τ` in `Gal(E/F)` under the published `decompositionHom v t`.
7. `extensionClosureLift_completionTowerAut`: for `a ∈ E`, `λ (j_v (τ a)) = j_w a`. By
   `algebraMap_decompositionHom` and `finiteGaloisRestriction_apply`, `j_v (τ a)` is
   `κ (j_v a)`; step 3 finishes.
8. `cosetEmbedding_inv_of_projection`: if `projection c F E s₀ = τ`, then
   `cosetEmbedding c K v t s₀⁻¹ k = placeEmbedding v w k` for every `k ∈ K`. By definition
   the left side is `j_v (τ k)`. After applying the injective `λ`, step 7 gives `j_w k`,
   and `completionClosureEmbedding_algebraMap` with `extensionClosureLift_fieldEmbedding`
   shows that `λ (placeEmbedding v w k)` is the same element. So `s₀⁻¹` represents the
   place `w` in the sense of `RelativeWeilLocalCosets`.

## Section `LocalMaps`

The module makes `relativeGaloisTopology` (the discrete topology on `E ≃ₐ[F] E`) a local
instance, the topology for which `restrictionInclusion` and its open embedding property
are stated. The maps `ι` and `ψ` of the statement use the Krull topology instead. Fix `ι`
with `hι : IsLocalRelativeWeilMap v t e ι` and `s₀` with
`hs : projection c F E s₀ = τ`.

1. `exists_factorThrough`: a continuous homomorphism with values in the range of a
   topological embedding `i` factors continuously through `i`. The factor is the
   codomain restriction followed by `InductionAlong.rangeInverse`, which is continuous by
   `InductionAlong.continuous_rangeInverse`.
2. `completionWeilMap_conj_mem`: for every `y` in the Weil group of `towerPadicField v w`,
   `s₀⁻¹ * ι (completionWeilMap v w y) * s₀` lies in the range of `restrictionInclusion`.
   This is the published criterion `conj_mem_range_restrictionInclusion_iff` of
   `RelativeWeilLocalCosets`, applied to `discreteLocalMap ι` (the same homomorphism with
   the discrete topology), to the Galois condition `hι.2.1`, and to the representative
   `s₀⁻¹` of `w` from step 8 of `Tower`.
3. `exists_towerLocalMap_discrete`: `conjCompletionMap` is the continuous map
   `y ↦ s₀⁻¹ * ι (completionWeilMap v w y) * s₀`. By steps 1 and 2 and the published
   `isOpenEmbedding_restrictionInclusion`, it factors through `restrictionInclusion`.
   Precomposing with `primeChange` (prime transport from `padicField w`) gives
   `ψ : W_{K_w} →ₜ* RelativeWeilGroup c K E` with
   `restrictionInclusion c F E K h (ψ g) = s₀⁻¹ * ι (completionWeilMap v w g') * s₀`.
4. `krullLocalMap` and `exists_towerLocalMap` read `ψ` for the Krull topology on
   `Gal(E/K)` by the published `continuous_krull_of_relativeGalois`; the underlying
   homomorphism is unchanged.
5. `towerLocalMap_projection` (Galois condition for `ψ`): for `g ∈ W_{K_w}` and `a ∈ E`,
   `j_w (projection c K E (ψ g) a) = g (j_w a)`, where `g` acts through its Galois
   projection. Write `f = completionWeilMap v w g'`. The identity of step 3 gives
   `ι f * s₀ = s₀ * restrictionInclusion (ψ g)`; projecting to `Gal(E/F)` with
   `projection_restrictionInclusion` gives
   `projection (ι f) (τ a) = τ (projection (ψ g) a)`. Using step 7 of `Tower` twice and
   `hι.2.1`, the left side of the claim becomes `λ (f (j_v (τ a)))`. The published
   `localProjection_extensionWeilMap` and `extensionClosureLift_galoisMap` move `λ` past
   `f`, and `localProjection_padicFieldAtWeilEquiv` removes prime transport.
6. `towerLocalMap_reciprocity` (reciprocity condition for `ψ` and `e'`): for `y` in the
   Weil group of `towerPadicField w t`,
   `ψ (completionWeilMap w t y) =
   (inclusion c K E (IdeleClassGroup.ofAdicCompletion (𝓞 E) E t (reciprocityUnits e' y)))⁻¹`.
   Write `y = towerWeilEquiv x` and `a = reciprocityUnits e x`, so that
   `reciprocityUnits e' y = a` by step 5 of `Tower`. Let
   `x' = finiteGaloisAbsoluteConjugation ... κ x` (module
   `Langlands.Weil.Local.FiniteGaloisAbsoluteConjugation`). The published
   `extensionWeilMap_finiteGaloisAbsoluteConjugation` gives
   `completionWeilMap v t x' = galoisConjugationWeil κ (completionWeilMap v t x)`, and
   the published `reciprocityUnits_finiteGaloisAbsoluteConjugation` (naturality of
   geometric reciprocity, using `hι.1`) gives `reciprocityUnits e x' = τ_t(a)`, with
   `τ_t = completionTowerRestriction`. Put
   `d = inclusion c F E (ofAdicCompletion t a)`. The published `conjugation` formula of
   `RelativeWeilGroup` with `hs`, and the published
   `relativeIdeleClassAut_decompositionHom_ofAdicCompletion`, give
   `s₀ * d * s₀⁻¹ = inclusion c F E (ofAdicCompletion t (τ_t a))`. By the injectivity of
   `restrictionInclusion` (`restrictionInclusion_injective`) it suffices to compare
   images in `W_{E/F}`. There the image of the left side is, by step 3,
   `completionWeilMap_tower` and `hι.2.2` applied to `x'`,
   `s₀⁻¹ * (s₀ * d * s₀⁻¹)⁻¹ * s₀ = d⁻¹`, and the image of the right side is `d⁻¹` by
   `restrictionInclusion_inclusion`.
7. `exists_isLocalRelativeWeilMap_tower`: the published `projection_surjective` gives
   `s₀` over `τ`; step 4 gives `ψ`; the conditions of `IsLocalRelativeWeilMap w t e' ψ`
   are `he'`, step 5 and step 6. The witness is `s₀⁻¹`, for which
   `s₀⁻¹ * ι (...) * (s₀⁻¹)⁻¹` is the identity of step 3.

## The theorem

`localRelativeWeilMapTower` introduces the data of the statement, installs
`IsGalois K E` from `IsGalois.tower_top_of_isGalois F K E` (the instance used in the
statement), and applies `exists_isLocalRelativeWeilMap_tower`.

## Imports

- `Langlands.ClassFieldTheory.Global.RelativeWeilLocalTowerStatement`, the target statement.
- `Langlands.ClassFieldTheory.Global.RelativeWeilLocalCosets`: `closurePlaceEmbedding`,
  `cosetEmbedding`, `placeEmbedding` and `conj_mem_range_restrictionInclusion_iff`.
- `Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapPlaceConjugacy`, which brings in
  `Langlands.Weil.Local.FiniteGaloisTower`,
  `Langlands.Weil.Local.FiniteGaloisAbsoluteConjugation` and
  `Langlands.ClassFieldTheory.Global.CohomologyMaps`.
- `Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapReduction`:
  `continuous_krull_of_relativeGalois`.
- `Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferReduction`, which brings in
  `discreteLocalMap` from
  `Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionStatement`.
- `Langlands.ClassFieldTheory.Local.WeilReciprocityUniquenessProof`:
  `geometricWeilReciprocityUniqueness`.

## Relation to the source

The statement is the finite-level form of the restriction of Tate's local-global map
`θ_v` to `W_{K_w}` (J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33,
Part II (1979), §1.2 and Proposition (1.6.1)); its Markdown explains why the Library's
fixed local closures introduce the conjugation by `s`. The proof here does not follow a
proof in the source: it constructs `ψ` directly by conjugation and checks the conditions
of `IsLocalRelativeWeilMap`.
