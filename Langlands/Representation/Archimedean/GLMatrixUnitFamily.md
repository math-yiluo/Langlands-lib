# Families of operators with the commutation relations of the matrix units of `𝔤𝔩_n`

A representation of `𝔤𝔩_n(ℂ)` on a complex vector space `V` is determined by the operators
`e_{ij}` by which the matrix units `E_{ij}` act. This module works directly with such a family
`e : Fin n → Fin n → Module.End ℂ V` and the relations it satisfies, without a Lie algebra
homomorphism. It provides weight spaces, block Casimir operators, block highest weight vectors
and lowering closures, and proves orthogonality of block isotypic subspaces for unitary
`𝔤𝔩_n` families. The results apply to the `𝔤𝔩_n` extension of a representation of `𝔰𝔩_n(ℂ)`
in `SpecialLinearGLExtension` and the induced actions on functions of index pairs in
`KoszulSlotOperators`. All declarations are in namespace `Langlands.Archimedean`.

## Conventions

Weights are integer vectors `ν : Fin n → ℤ`. For a block `A : Finset (Fin n)`, two indices are
in the same block (`SameBlock A i j`) when both or neither lie in `A`; the block subalgebra
`𝔤𝔩_A × 𝔤𝔩_{Aᶜ}` is spanned by the `E_{ij}` with `SameBlock A i j`. For `A = univ` all indices
are in the same block (`sameBlock_univ`). Raising operators of the blocks are the `e_{ij}` with
`i < j` in the same block, lowering operators those with `j < i`.

## Definitions

- `IsGLFamily e`: `e_{ij} e_{kl} = e_{kl} e_{ij} + δ_{jk} e_{il} - δ_{li} e_{kj}` for all
  indices, the relations `[E_{ij}, E_{kl}] = δ_{jk} E_{il} - δ_{li} E_{kj}`.
- `wt e ν`: the weight space `{v | e_{ii} v = ν_i v for all i}` (`mem_wt`).
- `rootVec i j = e_i - e_j` and `weightDepth ν = ∑_k k ν_k`; `weightDepth_add`,
  `weightDepth_rootVec` (the depth of `e_i - e_j` is `i - j`, so lowering operators increase the
  depth).
- `SameBlock A`, with `SameBlock.refl`, `.symm`, `.trans`, `sameBlock_univ`.
- `blockCasimir A e = ∑_{i, j same block} e_{ij} e_{ji}`, the Casimir element of the block
  subalgebra for the trace form; `blockTrace A e = ∑_{a ∈ A} e_{aa}`.
- `hwSpace A e ν`: the vectors of weight `ν` killed by the raising operators of the blocks
  (`mem_hwSpace`).
- `lowerIter A e W k` is the span of the images of `W` under words of length at most `k` in
  the lowering operators. Taking the supremum over `k` gives `lowerSpan A e W`.
- `wtLE e ν`: the span of `wt e ν` and of the weight spaces of weights of larger depth.
- `blockIsotypic A e ν = lowerSpan A e (hwSpace A e ν)`: for a representation of the block
  subalgebra that is completely reducible, the sum of the irreducible submodules of highest
  weight `ν`.
- `IsUnitaryFamily e` (for `V` an inner product space): `⟪e_{ij} u, w⟫ = ⟪u, e_{ji} w⟫`.

## Results

For a family with `IsGLFamily e`:

- `sum_sum_eq_sum_lt_add_diag`: a double sum over `Fin n × Fin n` split into the pairs `i < j`
  (both orders) and the diagonal.
- `IsGLFamily.apply_apply`, `IsGLFamily.apply_mem_wt`, `IsGLFamily.map_wt_le`: `e_{ij}` maps
  `wt e ν` into `wt e (ν + rootVec i j)`.
- `IsGLFamily.commute_blockCasimir`, `IsGLFamily.commute_blockTrace`: the block Casimir and the
  block trace commute with every `e_{kl}`, `k`, `l` in the same block.
- `IsGLFamily.blockCasimir_apply_of_mem_wt`: on `v ∈ wt e ν`,
  `blockCasimir A e v = (∑ ν_i² + ∑_{i < j same block} (ν_i - ν_j)) v
  + 2 ∑_{i < j same block} e_{ji} e_{ij} v`, by `e_{ij} e_{ji} = e_{ji} e_{ij} + e_{ii} - e_{jj}`.
- Lowering closures: `lowerIter_mono`, `mem_lowerSpan_iff`, `le_lowerSpan`,
  `apply_mem_lowerSpan_of_lt` (stable under lowering operators), `lowerSpan_le` (contained in
  every lowering-stable subspace containing `W`), and `apply_mem_lowerSpan`: if `W`
  is stable under the raising operators and the diagonal `e_{ii}`, then `lowerSpan A e W` is
  stable under all block operators `e_{ij}`. The proof is by induction on the word length,
  moving a raising operator past a lowering operator with the commutation relations
  (`apply_mem_lowerIter`).
- `hwSpace_stable`: `hwSpace A e ν` is stable under the raising and diagonal operators.
- `lowerSpan_le_wtLE`: the lowering closure of a subspace of `wt e ν` lies in `wtLE e ν`
  (`apply_mem_wtLE`).

For a unitary family on an inner product space:

- `IsUnitaryFamily.inner_eq_zero_of_mem_wt`: weight spaces of distinct weights are orthogonal,
  since each `e_{ii}` is self-adjoint.
- With `IsGLFamily e` as well, `inner_eq_zero_of_mem_hwSpace_of_mem_blockIsotypic` shows that
  if `ν ≠ ν'` and `weightDepth ν ≤ weightDepth ν'`, a block highest weight vector of weight
  `ν` is orthogonal to `blockIsotypic A e ν'`, which lies in `wtLE e ν'`.
- With the same family hypotheses, `inner_eq_zero_of_mem_blockIsotypic` gives
  `blockIsotypic A e ν ⟂ blockIsotypic A e ν'` for `ν ≠ ν'`. Order the weights so that `ν`
  has smaller or equal depth. The orthogonal complement of `blockIsotypic A e ν'` contains
  `hwSpace A e ν` and is stable under the lowering operators because their adjoints preserve
  `blockIsotypic A e ν'`. So it contains `blockIsotypic A e ν` by `lowerSpan_le`.
