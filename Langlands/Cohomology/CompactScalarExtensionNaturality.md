# Naturality of the extension-of-scalars map for maps of spaces

The module `Langlands.Cohomology.CompactScalarExtensionNaturality` shows that the
extension-of-scalars map `CompactScalarExtensionMap.baseChangeMap`, computed with acyclic
resolutions through `CompactScalarExtensionMap.resRho`, is natural for continuous maps of
compact Hausdorff spaces. Cohomology is pulled back along `f : X ⟶ Y` with a coefficient map
into a direct image (`TopologicalDerivedSections.cohomologyPushforwardMap`). The resolutions are
compared by a cochain map into the degreewise direct image. All declarations are in the
namespace `Langlands.Cohomology.CompactScalarExtensionNaturality`.

## Naturality of the pullback in the coefficients

For a commutative ring `R`, a continuous map `f : X ⟶ Y` and `n : ℕ`:

- `cohomologyPushforwardMap_naturality_left`: for `c : A ⟶ A'` on `Y` and
  `a : A' ⟶ f_* B`, the map induced by `c` followed by the pullback with coefficient map `a` is
  the pullback with coefficient map `c ≫ a`.
- `cohomologyPushforwardMap_naturality_right`: for `a : A ⟶ f_* B` and `d : B ⟶ B'` on `X`, the
  pullback with `a` followed by the map induced by `d` is the pullback with `a ≫ f_* d`.

Both follow from the naturality of `TopologicalDerivedSections.cohomologyPullback` and of the
adjunction between inverse and direct image (`Adjunction.homEquiv_naturality_left_symm`,
`Adjunction.homEquiv_naturality_right_symm`).

## Naturality of `resRho`

Let `K → L` be a field extension and `X`, `Y` compact Hausdorff spaces. Take sheaves of
`L`-modules `F_Y` on `Y` and `F_X` on `X`, with quasi-isomorphisms `εY : F_Y[0] ⟶ Ω_Y` and
`εX : F_X[0] ⟶ Ω_X`. Assume the terms of `Ω_Y` and `Ω_X` have no ordinary cohomology in positive
degrees (`hΩY`, `hΩX`). Let `a : F_Y ⟶ f_* F_X` and let `k : Ω_Y ⟶ f_* Ω_X` be a cochain map
into the degreewise direct image with `εY.f 0 ≫ k.f 0 = a ≫ f_* (εX.f 0)` (hypothesis `hk`).

- `resPushforward f a` and `resPushforwardComplex f k` are the restrictions of scalars of `a`
  and `k`. The direct image commutes with restriction of scalars by definition.
  `resAug_comp_resPushforwardComplex` is `hk` after restriction of scalars.
- `sectionsPushforwardMap_res`: the global sections
  (`TopologicalDerivedSections.sectionsPushforwardMap`) of the restricted cochain map are the
  restriction of scalars of the global sections of `k`. Both are computed degreewise by
  `sectionsPushforwardMap_f`.
- `resRho_naturality`: `resRho εY hΩY n`, followed by the map induced on the cohomology of
  global sections by `k`, equals the pullback `cohomologyPushforwardMap K f n (res a)` followed
  by `resRho εX hΩX n`. The proof applies
  `TopologicalDerivedSections.resolutionComparison_cohomologyPushforwardMap` over `K` to the
  restricted resolutions. It then inverts the comparison maps and moves the homology map
  through `ShortComplex.mapHomologyIso` (`ShortComplex.mapHomologyIso_hom_naturality`).

## Naturality of `baseChangeMap`

Let moreover `F_YK`, `F_XK` be sheaves of `K`-modules with `φY : F_YK ⟶ res F_Y`,
`φX : F_XK ⟶ res F_X` and `aK : F_YK ⟶ f_* F_XK`. Assume `φY ≫ res a = aK ≫ f_* φX`
(hypothesis `hφ`).

- `baseChangeMap_naturality`: `baseChangeMap φX n (resRho εX hΩX n)` composed with the base
  change `L ⊗ (cohomologyPushforwardMap K f n aK)` equals the map induced by `k` on the
  cohomology of global sections composed with `baseChangeMap φY n (resRho εY hΩY n)`. On a pure
  tensor `l ⊗ x` both sides are `l` times the image of `x`. The two images agree by
  `resRho_naturality` and the two naturality lemmas of the first section.

With the bijectivity of `CompactScalarExtensionMap.bijective_baseChangeMap_resRho`, this makes
the isomorphisms `CompactScalarExtensionMap.baseChangeEquiv` natural for such data.

## Provenance

This is an internal result, the naturality of the comparison
`L ⊗[K] Hⁿ(X, F_K) ≃ Hⁿ(Γ(X, Ω))` of `Langlands.Cohomology.CompactScalarExtensionMap`. It
combines that module with the computation of cohomology pullback by right resolutions in
`Langlands.Cohomology.TopologicalCohomologyPullbackResolution`.
