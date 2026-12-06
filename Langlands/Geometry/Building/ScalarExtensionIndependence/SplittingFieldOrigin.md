# The Chevalley point over an intermediate splitting field

Let `k ⊆ K ⊆ L` be finite Galois extensions of `k` (with `L/K` Galois), `P` a Galois-compatible
pinning over `K`, `B` building data over `k` with `hjP`, and `C' = pinnedSplitBuildingData hv
hH P B hjP` the building data of `G ×ₖ K` on `(P.torus)_K`. A Galois-compatible pinning `Q` over
`L` restricts to a pinning `Q.baseChangeTower K` of `G ×ₖ K` over `L`. This module computes the
normalized split point of the restriction and shows that the Chevalley point of `C'` for the
restriction of the fresh pinning `Q = freshPinning P B hjP L hjcP hTL` is fixed by `Aut_k(K)`.

## Statements

- `normalizedSplitChevalleyOrigin_baseChangeTower`: for a pinning `Q` over `L` representing the
  centralizer, and `a`, `ha`, `hCa` exhibiting the maximal split torus of `C'` as a largest
  split subtorus of `(Q.torus)_K`, the normalized split point of `Q.baseChangeTower K` is the
  tower transport (along `torusTowerIso k K L Q.torus` and `(towerBaseChangeIso k K L G).symm`)
  of the normalized split point of `Q`.
- `scaleTop_chevalleyPoint_baseChangeTower`: for the fresh pinning `Q` over `L`, the values of
  the Chevalley point `C'.chevalleyPoint` of `Q.baseChangeTower K`, scaled by the ramification
  index `e(L/K)`, are the values of the restriction `towerFieldRestrict` to `K` of the
  normalized split point of `Q`.
- `galoisAction_normalizedSplitChevalleyOrigin_freshPinning`: the normalized split point of the
  fresh pinning over `L` is fixed by `Aut_k(L)`.
- `galoisAction_chevalleyPoint_baseChangeTower`: **the Chevalley point over the intermediate
  field is Galois fixed**: the Chevalley point of `C'` for `Q.baseChangeTower K` is fixed by
  `Aut_k(K)`.

## Proofs

For the first statement, `quasiSplitFiniteSeparableExtension_factorization` for `Q`, `B`, `C'`
(with `ℓ = K`) and `quasiSplitFiniteSeparableExtension_chevalleyPoint` show that the split map
sends the Chevalley point of `C'` to the apartment point whose image in the building is the
transport of the normalized split point of `Q`
(`pinnedGaloisBuildingExtension_origin`). The apartment map of the restricted split apartment
is injective (`KPApartmentData.apartmentMap_injective`, for the split maximal torus of
`Q.baseChangeTower K`), and the chart value at the Chevalley point is the normalized split point
of the restriction.

For the second statement, the torus of `Q` is `P.torus`, so the factor of the maximal split
torus of `C'` through `(Q.torus)_K` is the identity (it composes with the monomorphism
`(P.inclusion)_K` to the inclusion). The Chevalley point is defined
(`IntegerValuationBuildingData.chevalleyPoint_val`, `chevalleyRootFunctionFamily`,
`torusFieldRestrictedRootFunctionFamily`) as a field restriction of the torus restriction along
this factor, and the torus restriction along the identity is the family itself
(`torusRestrictedRootFunctionFamily_id`). Using the scaling relation
`normalizedSplitChevalleyOrigin_scale` and the first statement, the scaled values are the field
restriction of the tower transport of the normalized split point of `Q`, which is
`towerFieldRestrict`.

The third statement follows from `normalizedSplitChevalleyOrigin_scale` and the Galois
invariance of the Henselian split point (`galoisAction_henselianSplitChevalleyOrigin`). For the
fourth, scaling by `e(L/K) > 0` is injective (`scaleTop_strictMono`), so it suffices to compare
scaled values, which by the second statement are values of `towerFieldRestrict` of a family fixed
by `Aut_k(L)`; such a restriction is fixed by `Aut_k(K)`
(`galoisAction_towerFieldRestrict_of_fixed`).
