# The scalar extension to an intermediate splitting field

Let `k ⊆ K ⊆ L` be finite Galois extensions (with `L/K` Galois), `P` a Galois-compatible
pinning over `K`, `B` building data over `k` with `hjP`, `hjcP`, and suppose `P.torus` splits
over `L` (`hTL`). Let `Q = freshPinning P B hjP L hjcP hTL` and
`C' = pinnedSplitBuildingData hv hH P B hjP`. This module identifies the quasi-split scalar
extension from `k` to the field `K` itself, built through `L` with the pinning `Q` and the
building data `C'`, with the pinned extension of `P`.

## Statements

- `baseChange_torusCentralizerFactor_comp`: the base change to `K` of the factorization
  `s ≫ P.inclusion = B.i` of the maximal split torus through `P.torus`
  (`s = torusCentralizerFactor B.i hjP`).
- `quasiSplitFiniteSeparableExtension_embedding_eq_pinned`: for `a`, `ha`, `hCa` exhibiting the
  maximal split torus `(P.torus)_K` of `C'` as a largest split subtorus of `(Q.torus)_K`,

  `(quasiSplitFiniteSeparableExtension (ℓ := K) (K := L) hv hH Q B hjP hjcP C' a ha hCa).embedding x
    = B.pinnedGaloisBuildingExtension hv hH P hjP hjcP x`.

## Proof

Both maps go from the building of `B` to the building of `normalizedSplitChevalleyApartment hv
hH P`, the apartment class of `C'`. The pinned extension is the unique injective map satisfying
`IsGaloisScalarExtension` for `P` (`existsUnique_pinnedGaloisBuildingExtension`), so it suffices
to check that the embedding `θ'` satisfies it. Equivariance is part of the scalar extension.
On the apartment of `B.S`, `θ'` is affine through the Chevalley point of `Q`, with linear part
`e(K/k)` times the scalar extension direction
(`quasiSplitFiniteSeparableExtension_apartmentMap_vadd` with the factor of the first
statement), and it sends the Chevalley point of `Q` to the Chevalley point `c` of `C'` for
`Q.baseChangeTower K`. So on the apartment `θ'` is the affine map
`B.splitApartmentExtension … o c e(K/k)` (`splitApartmentExtension_mk_vadd`,
`splitApartmentExtension_origin`, `descentCocharacterMap_eq_scalarExtensionDirection`). Its
values are Galois fixed because `c` is (`galoisAction_chevalleyPoint_baseChangeTower` and
`splitApartmentExtension_galoisFixed`).
