# Nearby cycles of strict charts under an extension of the constants

Module `Langlands.Correspondence.Laumon.EndConstantExtensionNearby`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.EndConstantExtensionModel` (the morphism of nearby-cycles models
`traitNearbyModelExtensionMap`) and `Langlands.Correspondence.Laumon.PointStalkPullback` (stalks
along a map of special fibres). From the `weil-conjectures` package it imports
`WeilConjectures.SixFunctors.NearbyCycles.ExchangeCoherence`, which provides the pullback exchange
`NearbyCyclesModel.Hom.pullbackExchange` and its square law
`NearbyCyclesModel.Hom.pullbackExchange_square`, and the tactics `fo_apply` and `transport_exact`.

Let `k → k₁` be a field extension. Take charts `f : X ⟶ Spec (endRing k)` and
`f₁ : X₁ ⟶ Spec (endRing k₁)`, and a map `g : X₁ ⟶ X` over `Spec (endRingMap k k₁)`. Let
`Φ = traitNearbyModelExtensionMap g hg`, and let `s` be its map of special fibres. For complexes
`B` on `X` and `B₁` on `X₁` with a map `e : Lg^* B ⟶ B₁`, the module constructs the comparison
of nearby cycles `nearbyExtensionMap : Ls^* Ψ(B^nr) ⟶ Ψ(B₁^nr)`. For finite fields `k`, `k₁`
and a Cartesian chart square, it is an isomorphism when the coefficient morphism `e` is an
isomorphism (for an arbitrary `e`, for instance `e = 0`, it need not be). It is compatible
with the arithmetic actions. This is the nearby-cycles part of the base change of local Fourier
transformations in Laumon (1987), (2.5.2), p. 165. After strict henselization the trait does not
change (`EndConstantExtensionBijective`), so the comparison is the pullback exchange of a morphism
of nearby-cycles models.

## The comparison and its invertibility

- `strictChartExtensionMap_commSq`: the square `Φ ≫ p = p₁ ≫ g` of the map of strict charts
  with the projections to `X` and `X₁`.
- `nearbyExtensionMap Λ g hg e` is the pullback exchange of `Φ` at `Lp^* B`, followed by `Ψ` of
  the comparison `LΦ^* Lp^* B ≅ Lp₁^* Lg^* B` and of `Lp₁^*(e)`. `nearbyExtensionMap_eq` unfolds
  it.
- `isIso_nearbyExtensionMap`: for finite fields, if the map of strict charts and `e` are
  isomorphisms, so is `nearbyExtensionMap`. The map of geometric generic fibres is then an
  isomorphism (`isIso_traitNearbyGenericExtensionMap`), so the pullback exchange is invertible by
  `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isIso`.

## Compatibility with the arithmetic actions

The action of `σ` on `Ψ(B^nr)` (`nearbyCyclesAction`) is the pullback exchange of the Galois
automorphism of the model, followed by `Ψ` of a comparison of pullbacks
(`nearbyCyclesAction_eq_exchange`). Suppose `endClosureMap k k₁` intertwines `σ` and `σ₁`. Then
the Galois automorphisms and `Φ` form a commutative square of morphisms of models, and the square
law of pullback exchanges shows that `nearbyExtensionMap` carries the action of `σ` to that of
`σ₁`.

- `extension_cube_coherence` and `extension_exchange_action` are the category-level statements,
  for arbitrary functors and natural transformations. The first is the coherence of the
  comparison isomorphisms in the cube with faces `Φ ≫ p = p₁ ≫ g`, `G ≫ p = p` and
  `G₁ ≫ p₁ = p₁`. It follows from three associativity identities through the common composite
  `p₁ ≫ g`. The second deduces the compatibility of `αΦ ≫ Ψ₁(pΦ⁻¹ ≫ Lp₁(e))` with the actions
  from the square law and that coherence.
- `nearbyPullbackExchange_square` restates `NearbyCyclesModel.Hom.pullbackExchange_square`.
  `extension_cube_coherence_schemes` instantiates the coherence over abstract schemes.
- `nearbyExchange_action`: let `Φ : M₁ ⟶ M` be a morphism of models indexed by the maps
  `Φt : T₁ → T` and `s : S₁ → S`, with `Φt ≫ p = p₁ ≫ g`. Let `G` be an endomorphism of models
  of `M` indexed by `Gt` and `sG`, and `G₁` one of `M₁` indexed by `G₁t` and `sG₁`, lying over
  `X` and `X₁` (`Gt ≫ p = p`, `G₁t ≫ p₁ = p₁`). Assume `G₁ ≫ Φ = Φ ≫ G` on total spaces and on
  generic fibres, and that the index maps commute: `G₁t ≫ Φt = Φt ≫ Gt` and
  `sG₁ ≫ s = s ≫ sG`. Then the comparison carries the action of `G` to the action of `G₁`. The
  special-fibre commutation `sG₁ ≫ s = s ≫ sG` gives the comparison
  `pullbackSquareComparison` that appears in the conclusion.
- `traitNearbyModelGalois_total_comm` and `traitNearbyModelGalois_generic_comm`: the Galois
  automorphisms commute with `Φ`, from the Galois lemmas of `EndConstantExtensionModel`.
- `nearbyExtension_pointStalkAction`: let `σ`, `σ₁` be intertwined by `endClosureMap k k₁`, with
  induced automorphisms of the strict rings fixing the end rings (`hσ`, `hσ₁`). Let `x`, `x₁` be
  points of the special fibres and `e_F : Spec F₁ → Spec F` with `x₁ ≫ s = e_F ≫ x`. Let
  `τ`, `τ₁` be point maps with `x ≫ s_σ = Spec τ ≫ x`, `x₁ ≫ s_{σ₁} = Spec τ₁ ≫ x₁` and
  `Spec τ₁ ≫ e_F = e_F ≫ Spec τ`, where `s_σ`, `s_{σ₁}` are the Galois automorphisms of the
  special fibres. Then the map `pointStalkPullback` of `PointStalkPullback` built from
  `nearbyExtensionMap` intertwines
  `pointStalkAction` of `σ` at `x` with that of `σ₁` at `x₁` on every cohomology module. This is
  `pointStalkPullback_pointStalkAction` with the hypothesis on the actions supplied by
  `nearbyExchange_action`.

The scheme-level lemmas are applied with `fo_apply`, which gives every argument explicitly and
avoids kernel unfolding of derived functors. Restatements of `weil-conjectures` lemmas are proved
by `transport_exact`.
