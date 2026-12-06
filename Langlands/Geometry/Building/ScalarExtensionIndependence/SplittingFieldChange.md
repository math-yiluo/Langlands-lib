# Changing the splitting field of the quasi-split scalar extension

Let `k ⊆ ℓ ⊆ K ⊆ L` be fields with `ℓ/k` finite separable, `K/k`, `L/k`, `K/ℓ`, `L/ℓ` and `L/K`
finite Galois. Let `P : GaloisCompatiblePinningData k K G` be a pinning whose torus represents
the centralizer of the maximal split torus of `B` (`hjP`, `hjcP`) and splits over `L` (`hTL`),
and let `Q = freshPinning P B hjP L hjcP hTL` be the pinning over `L` with the same torus and
inclusion. For building data `C` of `G ×ₖ ℓ` with `a`, `ha`, `hCa`, this module shows that the
quasi-split scalar extension does not change when `K` is replaced by `L`.

## Statements

- `henselianRamificationIndex_mul_tower`: `e(K/ℓ) · e(L/K) = e(L/ℓ)` for the ramification
  indices of the normalized prolonged valuations (`henselianRamificationIndex_tower` three
  times, cancelling `e(ℓ/k) > 0`).
- `rationalPoints_map_inv_map_hom`: mapping a rational point along an isomorphism and back gives
  the point.
- `quasiSplitFiniteSeparableExtension_embedding_eq_freshPinning`: **changing the splitting
  field**: for every `x : B.ReducedBuilding`,

  `(quasiSplitFiniteSeparableExtension hv hH P B hjP hjcP C a ha hCa).embedding x =
    (quasiSplitFiniteSeparableExtension (K := L) hv hH Q B hjP hjcP C a ha hCa).embedding x`.

## Proof

Write `θ_P` and `θ_Q` for the two embeddings. By
`quasiSplitFiniteSeparableExtension_factorization'`:

- `H_P ∘ θ_P = tr_P ∘ F_P`, where `F_P = B.pinnedGaloisBuildingExtension hv hH P` and `tr_P` is
  the transport from `G ×ₖ K` to `(G ×ₖ ℓ) ×_ℓ K`;
- `H_Q ∘ θ_Q = tr_{ℓL} ∘ F_Q` with the transport `tr_{ℓL}` from `G ×ₖ L` to
  `(G ×ₖ ℓ) ×_ℓ L`;
- for the scalar extension `θ'` from `k` to `K` built through `L` with `Q` and with the
  building data `C' = pinnedSplitBuildingData hv hH P B hjP` (and `a = 𝟙`), the split map `J`
  satisfies `J ∘ θ' = tr_{KL} ∘ F_Q`. By `quasiSplitFiniteSeparableExtension_embedding_eq_pinned`,
  `θ' = F_P`.

Put `Ψ = tr_{ℓL} ∘ tr_{KL}⁻¹ ∘ J ∘ tr_P⁻¹ ∘ H_P`, a map from the building of `C` to the
building of the tower transport of the normalized split apartment of `Q`. The main step shows
`Ψ = H_Q` by the uniqueness lemma `eq_of_isGaloisScalarExtension_of_torus_eq` for `C` and the
restricted pinning `Q.baseChangeTower ℓ` over `L`. Both maps are injective. For `H_Q` the
characterization is part of the factorization. For `Ψ`:

- equivariance: `H_P`, `J` are equivariant for `rationalExtend`, the transports intertwine the
  actions through `rationalPoints.map` of the tower isomorphisms, and these are related by
  `rationalPoints_map_towerBaseChangeIso_rationalExtend` and the composition rule
  `fieldEmbeddingSectionHom_comp`;
- apartment chart: the composite `α_Ψ` of the charts `β_P`, `β_J` and the inverse apartment
  transports. On translates, `α_Ψ (w + y)` is the translate of `α_Ψ y` by the image of
  `e(K/ℓ) · scalarExtensionDirection K s w` under the three cocharacter transports and
  `e(L/K) · scalarExtensionDirection L (𝟙)`. Here the factor of the maximal split torus of `C'`
  through `(Q.torus)_K` is the identity, because it composes with the monomorphism
  `(P.inclusion)_K` to the inclusion. By `scalarExtensionDirection_tower_smul` and
  `henselianRamificationIndex_mul_tower` this is `e(L/ℓ) · scalarExtensionDirection L s w`;
- Galois fixedness: `α_Ψ` is the affine map `splitApartmentExtension` through the point
  `α_Ψ (c_P)`, where `c_P` is the Chevalley point of `C` for `P.baseChangeTower ℓ`. The chart
  `β_P` sends `c_P` to the transport of the normalized split point of `P`
  (`quasiSplitFiniteSeparableExtension_chevalleyPoint`, `pinnedGaloisBuildingExtension_origin`
  and injectivity of the apartment map), and `β_J` sends that point to the transport of the
  image of the Chevalley point of `B` under the pinned chart of `Q`. So `α_Ψ (c_P)` is the tower
  transport of a value of `B.pinnedApartmentExtension` for `Q`, which is fixed by `Aut_k(L)`
  (`pinnedApartmentExtension_galoisFixed`), hence by `Aut_ℓ(L)`
  (`RootFunctionFamily.galoisAction_tower_fixed_iff`). All values of the affine map are then
  fixed (`splitApartmentExtension_galoisFixed`).

Finally `H_Q (θ_P x) = Ψ (θ_P x)` is computed from the factorizations and `θ' = F_P`:
`Ψ (θ_P x) = tr_{ℓL} (tr_{KL}⁻¹ (J (F_P x))) = tr_{ℓL} (F_Q x) = H_Q (θ_Q x)`, and `H_Q` is
injective.
