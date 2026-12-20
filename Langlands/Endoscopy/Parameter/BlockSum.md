# Block-diagonal decompositions of local L-parameters

Module `Langlands.Endoscopy.Parameter.BlockSum`.

The comparisons of gamma quotients in the induction of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504), §§7.3–7.6, rest on the multiplicativity of gamma factors under direct sums
of parameters ("by the multiplicativity of γ_A-factors", §7.5, p. 132). This module expresses a
two-summand direct-sum decomposition `φ ≅ φ₁ ⊕ φ₂` of an L-parameter `LRep k W N` without
constructing direct sums, and shows that tensoring on the left preserves it. It contains no
gamma factors; the multiplicativity itself is stated for block-diagonal sums of any finite
number of summands as `Parameter.SumGammaStatement` (module `Parameter.SumGamma`), whose
hypothesis is the `r`-summand form of the relation below.

## `IsBlockSum φ φ₁ φ₂`

For parameters `φ : LRep k W N`, `φ₁ : LRep k W N₁` and `φ₂ : LRep k W N₂`,
`IsBlockSum φ φ₁ φ₂` says that `φ ≅ φ₁ ⊕ φ₂`: there are a bijection
`e : Fin N₁ ⊕ Fin N₂ ≃ Fin N` of index sets and a matrix `g ∈ GL_N(ℂ)` such that for every
point `x` of the source `LSource k W`,

`g φ(x) g⁻¹ = reindex e e (fromBlocks φ₁(x) 0 0 φ₂(x))`,

that is, after one change of basis every value of `φ` is the block-diagonal matrix with blocks
`φ₁(x)` and `φ₂(x)`, with the blocks placed along the index sets given by `e`. Allowing `e`
lets the relation express `φ ≅ φ₁ ⊕ φ₂` whether or not `N` is syntactically `N₁ + N₂`.
The relation is a statement about the matrix values only; it makes no further claim about the
two blocks.

## `tensorL_apply` and `IsBlockSum.tensor`

`tensorL_apply` records the entries of the tensor product `tensorL G φ` of
`Parameter.Tensor`: the entry at the pair of indices `(i, j)` of `Fin (M * N)`, read through
`finProdFinEquiv`, is the product of the corresponding entries of `G(x)` and of `φ(x)`. It
holds by definition.

`IsBlockSum.tensor` proves that tensoring with a fixed parameter `G : LRep k W M` on the left
preserves the relation: if `φ ≅ φ₁ ⊕ φ₂` then `G ⊗ φ ≅ (G ⊗ φ₁) ⊕ (G ⊗ φ₂)`. This is the
distributivity `G ⊗ (φ₁ ⊕ φ₂) = (G ⊗ φ₁) ⊕ (G ⊗ φ₂)`. The proof conjugates by
`tensorGL (1, g)` and uses the index bijection
`Fin (M N₁) ⊕ Fin (M N₂) ≃ Fin M × (Fin N₁ ⊕ Fin N₂) ≃ Fin M × Fin N ≃ Fin (M N)`,
then compares entries.
