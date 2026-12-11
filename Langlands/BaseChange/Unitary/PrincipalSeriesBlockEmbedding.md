# Block embeddings of general linear groups

Let `R` be a commutative ring, `β` a finite index type and `ι : β ↪ Fin n` an embedding.

## Block embedding

* `blockEquiv ι : β ⊕ (Fin n ∖ ι(β)) ≃ Fin n` splits the coordinates
  (`blockEquiv_symm_apply_range`, `blockEquiv_symm_apply_compl`).
* `blockMatrixHom ι : Matrix β β R →* Matrix (Fin n) (Fin n) R` places `A` on the
  coordinates `ι(β)` and the identity on the complement (the block matrix
  `fromBlocks A 0 0 1` reindexed by `blockEquiv ι`).
* `blockEmbed ι : GL_β(R) →* GL_n(R)` is the induced map on units. Its entries:
  `blockEmbed_apply_range` (`(ι a, ι b) ↦ A a b`), `blockEmbed_apply_left`,
  `blockEmbed_apply_right` (rows and columns outside `ι(β)` are those of the identity),
  `blockEmbed_entry_cases`.
* For `β` linearly ordered and `ι` strictly monotone, `blockEmbed ι` maps upper (lower)
  unipotent matrices to upper (lower) unipotent matrices (`blockEmbed_mem_upperUnipotent`,
  `blockEmbed_mem_lowerUnipotent`). It maps diagonal matrices to diagonal matrices
  (`blockEmbed_isDiag`), and over a field with a valuation it maps matrices with integral
  entries and integral inverse to such matrices (`blockEmbed_mem_integralMatrices`).
* `continuous_blockMatrixHom`, `continuous_blockEmbed`: both maps are continuous for a
  topology on `R`.

## Two coordinates

* `pairEmbedding p q h : Fin 2 ↪ Fin n` sends `0 ↦ p`, `1 ↦ q` for `p ≠ q`
  (`pairEmbedding_zero`, `pairEmbedding_one`); it is strictly monotone when `p < q`
  (`pairEmbedding_strictMono`).
* `swap_lt_swap_of_adjacent`: for adjacent coordinates `q = p + 1`, the transposition
  `(p q)` keeps the order of every pair `i < j` other than `(p, q)`.
* `upperUnipotent_mul_entry_adjacent`: for adjacent `p, q = p + 1` and upper unipotent
  `A, B`, `(A B)_{pq} = A_{pq} + B_{pq}`; `upperUnipotent_inv_entry_adjacent`:
  `(A⁻¹)_{pq} = -A_{pq}`.
* `blockEmbed_swapTwo`: the block embedding at `(p, q)` of the Weyl element of `GL₂` is the
  permutation matrix of `(p q)`.

## Elements of `GL₂`

* `upperRoot a = !![1, a; 0, 1]` with `upperRoot_add`, `upperRoot_zero`,
  `upperRoot_inv_val` (`u(a)⁻¹ = !![1, -a; 0, 1]`) and `continuous_upperRoot`.
* `torusTwo : Rˣ →* GL₂(R)`, `x ↦ diag(x, x⁻¹)`, diagonal (`torusTwo_isDiag`).
* `swapTwo`, the permutation matrix `!![0, 1; 1, 0]` of `swap 0 1` (`swapTwo_val`), an
  involution (`swapTwo_inv`).
* `lowerTwo a = !![-1, 0; a, 1]`, an involution (`lowerTwo_val`, `lowerTwo_inv_val`).

Identities:

* `torusTwo_conj_upperRoot`: `t(x) u(a) t(x)⁻¹ = u(x² a)`;
* `swapTwo_inv_conj_torusTwo`: `w₀⁻¹ t(x) w₀ = t(x)⁻¹`;
* `swapTwo_conj_upperRoot_val`: `w₀⁻¹ u(a) w₀ = !![1, 0; a, 1]`;
* `swapTwo_inv_mul_upperRoot`: for `a ≠ 0` in a field,
  `w₀⁻¹ u(a) = u(a⁻¹) · t(a)⁻¹ · !![-1, 0; a⁻¹, 1]`, the rank-one Iwasawa decomposition of
  `w₀⁻¹ u(a)`.
