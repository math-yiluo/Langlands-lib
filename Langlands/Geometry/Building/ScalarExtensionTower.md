# Factoring scalar extension through a common splitting field

This module builds the reduced-building map for a finite separable extension
`ℓ/k` out of two maps into a common larger field. The setting is a tower
`k ⊆ ℓ ⊆ K` with `ℓ/k` finite separable. The base field `k` carries a
surjective discrete valuation `v` with Henselian valuation ring. `B` is
reduced-building data for `G` over `(k, v)`. `C` is reduced-building data for
the base change of `G` to `ℓ`, built with the integer-normalized valuation
`henselianExtensionValuation hv hH ℓ`. `D` is apartment data over `K` for the
base change of a torus `T → G`.

The inputs are two reduced-building embeddings `F : B → D` and `H : C → D`
and two apartment charts `α` and `β` into the apartment of `D`.

* `F` is equivariant for `rationalExtend k K G`, and `H` is equivariant for
  `fieldEmbeddingSectionHom k ℓ K G`.
* `α` and `β` are compatible with the apartment maps of `B`, `C` and `D`.
* Every point in the image of `α` is fixed by the Galois action of
  `K ≃ₐ[k] K` on root-function families. The image of `β` is exactly the set
  of points fixed by `K ≃ₐ[ℓ] K`.

## Results

* `fieldEmbeddingSectionHom_rationalExtend`: extending a rational point of
  `G` first to `ℓ` and then from `ℓ` to `K` agrees with extending it
  directly from `k` to `K`.
* `embeddingThroughRange` and `embeddingThroughRange_comp`: an embedding
  `f : A ↪ C` factors through an embedding `g : B ↪ C` whose range contains
  that of `f`.
* `splitTower_apartment_range`: the image of `α` is contained in the image of
  `β`. An automorphism of `K` over `ℓ` is in particular an automorphism over
  `k`.
* `splitTower_building_range`: the image of `F` is contained in the image of
  `H`. Every point of `B` is a rational translate of an apartment point. The
  equivariance of the two maps and the first result above carry the
  apartment containment to the translate.
* `scalarExtensionThroughSplitTower`: the resulting
  `FiniteSeparableBuildingExtension B ℓ`. Its valuation is the normalized
  valuation `henselianExtensionValuation hv hH ℓ`, its ramification index is
  `henselianRamificationIndex hv hH ℓ`, its target is `C`, and its embedding
  is the unique map whose composite with `H` is `F`. Equivariance for
  `rationalExtend k ℓ G` follows from the equivariance of `F` and `H` and the
  injectivity of `H`.
* `scalarExtensionThroughSplitTower_comp`: the composite with `H` is `F`.
* `scalarExtensionThroughSplitTower_apartment`: if a chart
  `B.Apartment → C.Apartment` composed with `β` equals `α`, the factored
  embedding sends each apartment point of `B` to the apartment point given by
  that chart.
* `eq_scalarExtensionThroughSplitTower`: any map `B → C` that is equivariant
  for `rationalExtend k ℓ G` and whose composite with `H` agrees with `D`'s
  apartment map composed with `α` on the apartment of `B` equals the
  factored embedding.

The module does not construct the two split maps `F` and `H`. It also does
not prove that the result is independent of `K`, of the torus, or of the
apartment charts.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §7.9.2, constructs the
embedding of the building of a quasi-split group `G` into the building of
`G ×ₖ ℓ` from an injection of apartments, and observes that for a Galois
extension the image of the apartment is the Galois-fixed part of the larger
apartment. Applied to `K/k` and to `K/ℓ`, this places the image of the
apartment of `G` inside the image of the apartment of `G ×ₖ ℓ`, which is the
comparison `splitTower_apartment_range` makes for the given charts. The
factorization through `C` is then the compatibility of these embeddings in
the tower `k ⊆ ℓ ⊆ K`. Kaletha–Prasad build the apartment over `ℓ` with the
unique extension of the valuation of `k`. The building data `C` here use the
integer-normalized valuation instead. Its additive values are those of the
unique extension multiplied by `henselianRamificationIndex hv hH ℓ`.
