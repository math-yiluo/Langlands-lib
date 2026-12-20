# Splitting block presentations of L-parameters

Module `Langlands.Endoscopy.CoTempered.BlockSplit`. Its declarations are in the namespace
`Langlands.Endoscopy.Parameter`.

In the inductive steps of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups* (arXiv:2410.13504), §§7.4–7.5, an
L-parameter is written as a direct sum of blocks `ρ |·|^{c/2} ⊠ S_d`, and groups of these blocks
are then split off as direct summands ("by the multiplicativity of γ_A-factors", §7.5,
p. 132). The Library records such a description as `Presents κ B A M`
(`Langlands.Endoscopy.Parameter.BlockConjugacy`): the family of matrices `A` is
simultaneously conjugate to the block-diagonal sum of the blocks `B l`, `l ∈ M` (counted with
multiplicity). This module turns a presentation by a sum `M₁ + M₂` into a block sum
`IsBlockSum φ φ₁ φ₂` (`Langlands.Endoscopy.Parameter.BlockSum`) of L-parameters presented by
`M₁` and `M₂`. It also shows that the blocks of conjugate Weil representations are conjugate.
These are standard facts of linear algebra; the module gives its own proofs.

`SimConj A B` means that there are a bijection `e` of the index types and an invertible `P`
with `P A(t) = B(t) P` for all `t`, where `B(t)` is read in the indices of `A` through `e`.

## `IsBlockSum.exists_of_simConj`

Let `φ : LRep k W N` and let `A₁`, `A₂` be families of square matrices on finite index types
`m₁`, `m₂`. If the values of `φ` are simultaneously conjugate to `fromBlocks (A₁ x) 0 0 (A₂ x)`,
there are L-parameters `φ₁ : LRep k W (card m₁)` and `φ₂ : LRep k W (card m₂)` with
`IsBlockSum φ φ₁ φ₂`, `SimConj φ₁ A₁` and `SimConj φ₂ A₂`.

Proof: identify `m₁ ⊕ m₂` with `Fin (card m₁) ⊕ Fin (card m₂)` and compose with the bijection
`e` of the conjugacy, which gives `e' : Fin (card m₁) ⊕ Fin (card m₂) ≃ Fin N`. Read through
`e'`, the conjugate `P φ(x) P⁻¹` is block diagonal with diagonal blocks `A₁ x` and `A₂ x`
reindexed (`blockRead`). `IsBlockSum.of_blockDiagonal`
(`Langlands.Endoscopy.Parameter.BlockDiagonal`) gives the L-parameters `φ₁`, `φ₂` and the block
sum; their values are these diagonal blocks, so they are conjugate to `A₁` and `A₂` by the
identity matrix after reindexing.

## `Presents.exists_isBlockSum`

If `φ : LRep k W N` is presented by `M₁ + M₂` in a family of blocks `B`, there are `N₁`, `N₂`,
L-parameters `φ₁ : LRep k W N₁`, `φ₂ : LRep k W N₂` with `IsBlockSum φ φ₁ φ₂`, `φ₁` presented
by `M₁` and `φ₂` presented by `M₂`.

Proof: `Presents.exists_blockDiagonal` (`Langlands.Endoscopy.CoTempered.StandardBlockSum`)
gives block-diagonal families `D₁`, `D₂` presented by `M₁` and `M₂`. By `Presents.blockSum`,
`φ` is simultaneously conjugate to `fromBlocks D₁ 0 0 D₂`. `IsBlockSum.exists_of_simConj`
splits `φ`, and `Presents.congr` moves the presentations of `D₁` and `D₂` to `φ₁` and `φ₂`.

## Blocks with conjugate Weil factors

Here `F` is a `p`-adic field, `E` an extension, and `blockEntry F E τ c d`
(`Langlands.Endoscopy.Parameter.BlockGamma`) is the block `τ |·|^{c/2} ⊠ S_d` on
`weilSubgroup F E × SL₂`, with indices `Fin h × Fin d`.

- `blockEntry_eq_kronecker`: the value of `blockEntry F E τ c d` at `t = (w, s)` is the
  Kronecker product of `|w|^{c/2} τ(w, 1)` (with `|·|^{1/2}` the half norm `(artinNorm F E).half`)
  and the matrix `GlobalGL.arthurEntry d s` of `S_d`.
- `weilValues τ w`: the matrix `τ(w, 1)`, the restriction of `τ` to the Weil group.
- `blockEntry_simConj`: if `weilValues τ` and `weilValues τ'` are simultaneously conjugate, then
  so are `blockEntry F E τ c d` and `blockEntry F E τ' c d`, for every `c : ℤ` and `d : ℕ+`.
  If `P` conjugates the Weil values, then `P ⊗ 1` conjugates the blocks. The proof uses
  `blockEntry_eq_kronecker` and the mixed-product rule for Kronecker products; the scalar
  `|w|^{c/2}` commutes with `P`.
