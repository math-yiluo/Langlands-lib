# Admissible maps for isomorphisms: proof (KP Lemma 14.0.5)

Module `Langlands.Geometry.Building.Admissible.IsomorphismProof`.

The theorem `Langlands.Geometry.Building.admissibleIsomorphism` proves
`Langlands.Geometry.Building.AdmissibleIsomorphismStatement`, KP Lemma 14.0.5. Let `f : G ⟶ H`
be an isomorphism of connected reductive groups over a nonarchimedean local field `F`, and let
`B` and `B'` be the assignment's building data of `G` and `H`, with maximal split tori `S` and
`S'`. Write `V(S)` for the real cocharacter space of `S`, `A(S)` for the apartment, with
translation space `V(S)/V(S)^Φ` (`TranslationSpace`), and `φ_*` for the map `V(S) → V(S')`
induced by a torus map `φ` (`cocharacterMapReal`).

The proof works for any building data `B` of `G` and `B'` of `H` (`ValuationBuildingData`).
From the assignment it uses only the reflection data of the relative roots of `H`, the field
`(𝔅.datum F H hH).rootDatum`. The hypothesis `𝔅.IsValid` is not used.

## Lemmas on apartments

- `eq_zero_of_forall_translationAction_eq`: given reflection data `R` for the relative roots
  (`RelativeRootReflectionData`), a vector `c ∈ V(S)/V(S)^Φ` fixed by the linear action of every
  normalizer point (`translationAction`) is zero. Write `c = [v]`, and let `a` be a relative root.
  The representative of the reflection in `a` sends `a` to `a - ⟨a, a^∨⟩ a = -a`
  (`RelativeRootReflectionData.action`, `pair_self`). Applying the root form of `a` to the
  fixed-point equation for the inverse of that representative (`eval_normalizer_smul`) gives
  `⟨a, v⟩ = -⟨a, v⟩`. So `⟨a, v⟩ = 0` for every root, that is `v ∈ V(S)^Φ`.
- `KPApartmentData.Transfer.eq_e`: let `t` be a transfer of apartment classes along a surjective
  `θ : G₁(F) → G₂(F)`, with reflection data for the target. A map `b` of apartments with the
  linear part of `t.e` that intertwines the normalizer actions through `θ` equals `t.e`. Indeed
  `b = c + t.e` for a constant vector `c`. Every normalizer point of the target is `θ(n)` for a
  normalizer point `n` of the source (`mem_normalizerPoints_of_map`). Comparing `b(n · x₀)` and
  `t.e(n · x₀)` (`e_smul`, `smul_vadd`) shows that `c` is fixed by all of them, so `c = 0`.

## Charts at the base apartment

In namespace `ValuationBuildingData`:

- `IsChartTorusMap.isIso_groupHom`: for a chart at the base apartment, with torus map `φ` and
  `f(s) = h₁ φ(s) h₁⁻¹`, the map `φ` is an isomorphism. The image `f(S)` is a maximal split
  torus (`IsMaximalSplitTorus.comp_iso`), and it lies in the split torus `h₁ S' h₁⁻¹`.
- `IsChartTorusMap.exists_normalizer`: if moreover `σ : S ≅ S'` and `f(s) = h⁻¹ σ(s) h`, then
  `h h₁` normalizes `S'` (`IsNormalizingPoint`) and `(h h₁) · φ_*(v) = σ_*(v)` for `v ∈ V(S)`.
- `IsChartTorusMap.enlargedTranslation_snd`: for any chart torus map `φ`, the central component
  of the enlarged translation by `φ_*(v)` is `f_*` of that of `v`. Rational characters are
  invariant under inner automorphisms (`DominantMultiple.innerIso_hom_comp_character`).
- `exists_enlargedTranslation_snd_eq`: every `c ∈ V(A_G)` (`CentralFactor G`) is the central
  component of the enlarged translation by some `v ∈ V(S)^Φ`. Take `v = (f_A)_*(w)`, where
  `A_G` is the split component of `G` (`IsSplitComponent`, the maximal central split torus;
  `splitComponentStatement`) and `f_A : A_G → S` is its factorization through `S`
  (`relativeSplitCentralDirections`). Its image is `V(S)^Φ`, and `w` comes from the bijectivity
  of the restriction evaluation for `A_G` (`characterRestriction`,
  `BruhatTits.Cartan.restrictionEvaluation_bijective`).

## Existence by transport

- `exists_transfer_of_isIso`: the conjugacy of maximal split tori of `H`
  (`maximalSplitTorusConjugacy`), applied to `f(S)` and `S'`, gives `h ∈ H(F)` and `σ : S ≅ S'`
  with `B.i ≫ f ≫ inn(h) = σ ≫ B'.i`. The apartment class of `B` transported along `σ` and
  `f ≫ inn(h)` (`KPApartmentData.Transfer.ofTransport`) satisfies V 6 for the centralizer datum
  of `B'` (`IsOmegaCompatible.transport_basedIso`). By KP Proposition 6.2.6
  (`omegaCompatibleApartmentUniqueness`) it is the class of `B'`. This gives a transfer `t` along
  `g ↦ h f(g) h⁻¹` whose linear part is induced by `σ` (`congrRight_e_linear`,
  `cocharacterMapReal_hom`). The argument is the same as for `exists_transfer_innerIso` in
  `Langlands.Geometry.Building.ValuationBuildingSameGroupComparison`.
- The map is `Φ(y) = h⁻¹ · t(y)`, with `t = t.reducedBuildingEquiv`. It is `f`-equivariant
  because `t(g · y) = h f(g) h⁻¹ · t(y)` (`reducedBuildingEquiv_smul`,
  `map_comp_innerIso_apply`).
- `isChartTorusMap_transport` and `transport_translatedApartmentMap`: `f` maps `g S g⁻¹` into
  `k S' k⁻¹` through `σ`, where `k = f(g) h⁻¹`, and `Φ(g · x) = k · t.e(x)` for `x ∈ A(S)`. The
  chart map `t.e` is affine with linear part induced by `σ`. Hence `Φ` is `f`-admissible
  (`isAdmissibleMap_transport`).
- `isAdmissibleEnlargedMap_transport`: `(y, c) ↦ (Φ y, f_* c)` is an `f`-admissible map of
  enlarged buildings, with chart maps `(x, c) ↦ (t.e x, h · f_* c)`. The map `f_*` is
  `f`-equivariant (`centralFactorMap_smul`, `rationalCharacterValuation_characterRestrict`).
  The central components of translations match by `IsChartTorusMap.enlargedTranslation_snd`.
  The action of `h` on `V(A_H)` is a translation (`CentralFactor.smul_eq`).
- `Φ` is bijective: `t.reducedBuildingEquiv` is an equivalence and `h⁻¹` acts bijectively.

## Uniqueness

- `eq_of_map_smul_of_apartmentMap` and `eq_of_map_smul_of_enlargedApartmentMap`: two
  `f`-equivariant maps on the reduced (enlarged) building that agree on the (enlarged) base
  apartment are equal. The building is the union of the translates of the base apartment
  (`exists_smul_apartmentMap`).
- `IsChartTorusMap.mk_cocharacterMapReal_eq_zero`: for a chart torus map `φ` at the base
  apartment, `φ_*` maps `V(S)^Φ` into `V(S')^Φ`. By `exists_normalizer`, `(h h₁) · φ_*(v)` is
  `σ_*(v)`, whose class is the image of the class of `v` under the linear part of `t.e`.
- `translatedApartmentMap_eq_of_chart` (rigidity): let `a : A(S) → A(S')` satisfy
  `a([v] + x) = [φ_* v] + a(x)`. Suppose also that `x ↦ h₁ · a(x)` intertwines the action of
  each normalizer point `n` of `S` with the action of `f(n)`. Then `h₁ · a(x) = h⁻¹ · t.e(x)` in
  `B(H)`. The map `b(x) = (h h₁) · a(x)` has the linear part of `t.e`
  (`exists_normalizer`, `smul_vadd`, `translationAction_mk`). It intertwines the normalizer
  actions through `g ↦ h f(g) h⁻¹`: compare in `B(H)` (`normalizer_smul_apartmentMap`) and use
  the injectivity of `A(S') → B(H)` (`KPApartmentData.apartmentMap_injective`, KP
  Proposition 7.6.3). The map `g ↦ h f(g) h⁻¹` is surjective, so `b = t.e` by
  `KPApartmentData.Transfer.eq_e`.
- `eq_transport_of_isAdmissibleMap`: let `Ψ` be `f`-admissible. Its chart at `g = 1` gives `h₁`,
  `φ` and `a` with `Ψ(x) = h₁ · a(x)` on the base apartment. The intertwining hypothesis follows
  from the equivariance of `Ψ` and `normalizer_smul_apartmentMap`. So `Ψ = Φ` on the base
  apartment, hence everywhere.
- `exists_eq_centralTranslate_of_isAdmissibleEnlargedMap`: let `Φ'` be an `f`-admissible map of
  enlarged buildings, with chart `a : Ã(S) → Ã(S')` at `g = 1`, so
  `Φ'(x, c) = h₁ · a(x, c)` on the enlarged base apartment.
  1. The `A(S')`-coordinate of `a(x, c)` does not depend on `c`. Indeed `(x, c')` is the
     translate of `(x, c)` by some `v ∈ V(S)^Φ` (`exists_enlargedTranslation_snd_eq`), and the
     class of `φ_*(v)` is zero (`mk_cocharacterMapReal_eq_zero`).
  2. Hence `x ↦` (the `A(S')`-coordinate of `a(x, 0)`) satisfies the hypotheses of the
     rigidity lemma. The intertwining comes from the equivariance of `Φ'` and
     `normalizer_smul_enlargedApartmentMap`. So the reduced component of `Φ'(x, c)` is `Φ(x)`.
  3. The central coordinate of `a(x, c)` is `f_* c + δ` for a constant `δ`. Write `(x, c)` as
     the translate of `(x₀, 0)` by a vector of `V(S)`, and use
     `IsChartTorusMap.enlargedTranslation_snd`.
  4. Since `h₁ · (f_* c + δ) = f_* c + h₁ · δ` (`CentralFactor.smul_eq`), with `w = h₁ · δ` the
     maps `Φ'` and `z ↦ centralTranslate w (Φ z.1, f_* z.2)` agree on the enlarged base
     apartment. Both are `f`-equivariant (`centralTranslate_smul`), so they are equal.

## The theorem

`admissibleIsomorphism` takes `h`, `σ` and `t` from `exists_transfer_of_isIso`. The map
`g ↦ h f(g) h⁻¹` is surjective because it is induced by the isomorphism `f ≫ inn(h)`
(`rationalPoints.mapEquiv`). The reflection data are `(𝔅.datum F H hH).rootDatum`, and the five
assertions are the results above.

## Relation to the source

KP Lemma 14.0.5 says that the unique `f`-admissible map is the map induced by transport of
structure; the construction here is such a transport, made explicit by `exists_transfer_of_isIso`.
For uniqueness, the source uses that an `f`-admissible map is affine on each apartment with
bijective derivative, together with Corollary 4.2.21 (the only `G(k)`-equivariant
self-isometry of `B(G)` is the identity). The Lean proof instead compares an admissible map with
the transported one on the base apartment. They differ by a translation fixed by the relative
Weyl group, and such a translation is zero. This needs the reflection data of the relative roots
of `H` and none of the validity axioms.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1 and
Lemma 14.0.5 with its proof (printed pp.490–492 / PDF pp.521–523); Corollary 4.2.21;
Proposition 6.2.6; Proposition 7.6.3.
