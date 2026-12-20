# Diagonal blocks of a block-diagonal local parameter

Module `Langlands.Endoscopy.Parameter.BlockDiagonal`.

The relation `IsBlockSum φ φ₁ φ₂` of `Langlands.Endoscopy.Parameter.BlockSum` says that
`φ ≅ φ₁ ⊕ φ₂` for given parameters `φ₁` and `φ₂`. To use it, one has to produce the summands.
In the inductive steps of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups* (arXiv:2410.13504), §§7.4–7.5, a
parameter is first known to be conjugate to a block-diagonal matrix built from Jordan
blocks. The decompositions used there ("by the multiplicativity of γ_A-factors", §7.5,
p. 132) split this block-diagonal form into two groups of blocks. This module shows that the
two diagonal blocks of such a form are L-parameters in their own right, and that the original
parameter is their block sum. The statement is standard linear algebra; this module gives its
own proof.

## `blockRead e g U`

For `e : Fin N₁ ⊕ Fin N₂ ≃ Fin N` and `g, U ∈ GL_N(ℂ)`, `blockRead e g U` is the matrix
`g U g⁻¹` with rows and columns indexed by `Fin N₁ ⊕ Fin N₂` through `e`, that is
`reindex e.symm e.symm (g U g⁻¹)`. Its entry at `(i, j)` is the entry of `g U g⁻¹` at
`(e i, e j)` (`blockRead_apply`). It is multiplicative in `U` and sends `1` to `1`
(`blockRead_mul`, `blockRead_one`). Composing `e` with the exchange of the two summands
exchanges the two diagonal blocks and the two off-diagonal blocks (`blockRead_swap`).

## Matrix lemmas

- `aeval_fromBlocks_zero`: for a block-diagonal matrix `fromBlocks A 0 0 D` and a polynomial
  `p`, `p(fromBlocks A 0 0 D) = fromBlocks (p(A)) 0 0 (p(D))`.
- `aeval_units_conj`: `p(u P u⁻¹) = u p(P) u⁻¹` for a unit `u`.
- `aeval_minpoly_toLin'`: a square matrix is annihilated by the minimal polynomial of its
  linear map.
- `isSemisimple_toLin'_of_aeval`: a square matrix annihilated by a squarefree polynomial
  defines a semisimple endomorphism.
- `toBlocks₁₁_mul_of_toBlocks₁₂`: if the upper-right block of `M` vanishes, the upper-left
  block of `M M'` is the product of the upper-left blocks.

## `exists_firstBlock`

Let `φ : LRep k W N` and suppose that for every `x` the two off-diagonal blocks of
`blockRead e g (φ x)` vanish. Then there is an L-parameter `φ₁ : LRep k W N₁` whose value at
every `x` is the upper-left block of `blockRead e g (φ x)`.

The map `x ↦` (upper-left block) is multiplicative because the upper-right blocks vanish, and
it sends `1` to `1`. The value at `x⁻¹` is the inverse, so the map is a homomorphism into
`GL_{N₁}(ℂ)`. The three conditions in `IsL` carry over from `φ`:

- Semisimplicity on the Weil group. If `φ(w)` is semisimple, its minimal polynomial `p` is
  squarefree and `p(φ(w)) = 0`. Conjugation and reindexing commute with polynomials, so
  `p(blockRead e g (φ w)) = 0`. Since this matrix is block diagonal, `p` annihilates its
  upper-left block, which is therefore semisimple.
- Continuity on the Weil group. The upper-left block of `g M g⁻¹`, read through `e`, is a
  continuous function of the matrix `M`. Composing it with the continuous values of `φ` and
  with their inverses gives the values of `φ₁` and their inverses. This is continuity into
  `GL_{N₁}(ℂ)` (`Units.continuous_iff`).
- Algebraicity on the Deligne `SL₂`. The entry `(i, j)` of the block at `d ∈ SL₂` is
  `∑_{a,b} g_{e(i),a} φ(d)_{a,b} (g⁻¹)_{b,e(j)}`. Replacing each `φ(d)_{a,b}` by a polynomial
  in the entries of `d` gives a polynomial for the block entry.

## `IsBlockSum.of_blockDiagonal`

Under the same hypothesis, there are L-parameters `φ₁ : LRep k W N₁` and
`φ₂ : LRep k W N₂` such that `IsBlockSum φ φ₁ φ₂`. Moreover, the values of `φ₁` and `φ₂` are
the upper-left and lower-right blocks of `blockRead e g (φ x)`. The first block comes from
`exists_firstBlock`. The second comes from `exists_firstBlock` for `e` composed with the
exchange of summands (`blockRead_swap`). The decomposition `IsBlockSum φ φ₁ φ₂` uses the same
`e` and `g`, since `blockRead e g (φ x) = fromBlocks φ₁(x) 0 0 φ₂(x)`.
