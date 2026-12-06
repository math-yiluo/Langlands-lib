# The factorization of the quasi-split scalar extension through a split tower

The module `QuasiSplitFiniteSeparableExtension` defines, for a finite separable extension
`ℓ/k`, a finite Galois extension `K ⊇ ℓ` of `k`, a Galois-compatible pinning
`P : GaloisCompatiblePinningData k K G`, building data `B` over `k` and building data `C` of
`G ×ₖ ℓ`, the embedding of reduced buildings
`quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa`. Its construction chooses
(by `Classical.choose`) an injective map from the building of `C` into the building of the
normalized split apartment of `P` carried to the iterated base change `(G ×ₖ ℓ) ×_ℓ K`, and
characterizes the embedding by `eq_scalarExtensionThroughSplitTower`. This module exposes that
chosen map and the resulting factorization.

Throughout, `D = normalizedSplitChevalleyApartment hv hH P` and the transport of `D` to the
iterated base change is `D.transport e f hsq` with `e = torusTowerIso k ℓ K P.torus`,
`f = (towerBaseChangeIso k ℓ K G).symm` and `hsq = towerBaseChangeIso_square k ℓ K P.inclusion`.

## Statements

- `towerIteratedInclusion_mono`: the base change to `K` of the base change to `ℓ` of the
  closed inclusion `P.inclusion` is a monomorphism of schemes (closed immersions are stable
  under base change).
- `pinnedApartmentExtension_galoisFixed`: every value of the apartment chart
  `B.pinnedApartmentExtension` is fixed by `Aut_k(K)`. This is the inclusion `⊆` of
  `range_pinnedApartmentExtension`.
- `exists_towerSplitMap`: the proposition used in the construction of
  `quasiSplitFiniteSeparableExtension`: there are an injective map
  `H : C.ReducedBuilding ↪ (D.transport e f hsq).ReducedBuilding` and an apartment chart `β`
  such that `H` is equivariant for `rationalExtend ℓ K`, `H` restricted to the apartment of
  `C` is `β`, the image of `β` is the set of `Aut_ℓ(K)`-fixed points, `β` sends the Chevalley
  point of the restricted pinning `P.baseChangeTower ℓ` to its normalized split point, and `β`
  translates by `e(K/ℓ)` times `scalarExtensionDirection` at that point. It is proved by
  `exists_pinnedExtension_of_eq_chevalleyPoint` for `C` and `P.baseChangeTower ℓ`.
- `quasiSplitFiniteSeparableExtension_factorization`: for `H` and `β` as in
  `exists_towerSplitMap`, and in addition

  `H (θ x) = D.reducedBuildingTransportEquiv e f hsq (B.pinnedGaloisBuildingExtension x)`

  for all `x : B.ReducedBuilding`, where `θ` is the embedding of
  `quasiSplitFiniteSeparableExtension`.

## Proof of the factorization

The statement of `exists_towerSplitMap` is literally the proposition whose witness is chosen in
the construction of `quasiSplitFiniteSeparableExtension`, so by proof irrelevance
`Classical.choose` of `exists_towerSplitMap` is the chosen map. Its specification gives the
first five properties, and `scalarExtensionThroughIteratedSplitTower_comp` gives the
composite with the embedding.
