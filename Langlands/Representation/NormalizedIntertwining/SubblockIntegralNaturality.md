# Naturality of the standard intertwining integral in the blocks

Module `Langlands.Representation.NormalizedIntertwining.SubblockIntegralNaturality`.

Let `a i : π_i → π'_i` be intertwining maps between the blocks of two families over the
same block shape, and let `inducedBlockMap a s : I(π, s) → I(π', s)` be the induced map
(each `a i` twisted by the block parameter, then the product induction functor applied).
The theorem `intertwiningIntegral_inducedBlockMap` says: if `A` and `A'` are the values of
the standard intertwining integrals `M(σ, π, s)` and `M(σ, π', s)` (in the sense of
`IsIntertwiningIntegral` for the same measure), then

`A' (inducedBlockMap a s f) = inducedBlockMap (a ∘ σ⁻¹) (σ s) (A f)`

for every `f`: the standard intertwining integral is natural in the inducing
representation.

## Proof

Both values are characterized pointwise through `isIntertwiningIntegral_iff_coordinates`:
for each `g`, the value at `g` is the weak integral of the coordinate integrand. Applying
the external tensor product `m` of the maps `a i` to the weak integral for `π` gives a weak
integral for `π'` of the integrand of `inducedBlockMap a s f`, because `m` is an
intertwiner of the Levi representations. Weak integrals in a smooth representation are
unique (`SmoothWeakIntegral.HasIntegral.unique`, the Levi has a cofinal family of compact
open subgroups), so the two sides agree after the reindexing by `σ`, which commutes with
the tensor product of the block maps (`PiTensorProduct.map_reindex_symm`).
