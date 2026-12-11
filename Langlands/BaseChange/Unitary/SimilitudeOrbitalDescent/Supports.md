# Support subspaces of the matrix algebra of a similitude model

Let `C` be a similitude model over a field `F`, with matrix algebra
`R = ∏_w M_n(B_w)`, and let `P` be a standard Levi shape. `R` is an `F`-vector space through
the scalar matrices; `smul_entry` records that `s • A` has entries `scalar(s)_w · A_{w,i,j}`.

## Support subspaces

- `supportSubmodule S`: the matrices whose entries vanish at every position `(w, i, j)` not
  satisfying the predicate `S`. Lemmas: monotonicity, `supportSubmodule_congr`,
  `supportSubmodule_sup` (the sum of two support subspaces is the support subspace of the
  union of the positions), `disjoint_supportSubmodule` (disjoint positions give disjoint
  subspaces), and the top and bottom cases.
- `blockSupport P T`: positions `(w, i, j)` whose blocks `(P.blockOf w i, P.blockOf w j)`
  satisfy `T w`. With `a` the block of the row and `b` the block of the column:
  - `diagBlocks P`: `a = b` (block-diagonal matrices);
  - `upperBlocks P k`: `a + k + 1 ≤ b` (block distance at least `k + 1` above the diagonal);
  - `lowerBlocks P`: `b < a` (strictly below the diagonal blocks);
  - `layerBlocks P k`: `b = a + k + 1` (block distance exactly `k + 1`).
- `blockSupport_sup`, `blockSupport_congr`, `disjoint_blockSupport`, `blockSupport_eq_top`,
  `blockSupport_eq_bot` transfer the lattice lemmas to block supports.
- `length_blocks_le`: a block shape of `n` has at most `n` blocks (all blocks are nonempty).
- `diagBlocks_sup_offBlocks` and `disjoint_diagBlocks_offBlocks`: `R` is the direct sum of the
  block-diagonal part and of the strictly upper and strictly lower parts, which are disjoint
  (`disjoint_upperBlocks_lowerBlocks`).
- `upperBlocks_eq_layer_sup`, `disjoint_layerBlocks_upperBlocks`: the blocks at distance at
  least `k + 1` are the direct sum of the layer at distance `k + 1` and the blocks at distance
  at least `k + 2`; `upperBlocks_eq_bot`: nothing lies at distance more than `n`;
  `layerBlocks_le_upperBlocks`.
- `offBlockProjection_apply` unfolds the Library's projection `C.offBlockProjection P`, which
  is zero on block-diagonal matrices (`offBlockProjection_of_mem_diagBlocks`) and the identity
  on matrices with no entries in diagonal blocks (`offBlockProjection_of_mem_offBlocks`,
  `upperBlocks_le_offBlocks`, `lowerBlocks_le_offBlocks`).

## Conjugation

- `mul_mem_blockSupport`: `a X b` lies in every block support containing `X` when `a` and `b`
  are block diagonal, since the entries of `a X b` at a pair of blocks only involve the
  entries of `X` at the same pair of blocks.
- `conjLinear g`: the `F`-linear map `Y ↦ g Y g⁻¹` for a unit `g` of `R`, with
  `conjLinear_apply`, `conjLinear_mul`, `conjLinear_one`. By `conjLinear_mem_blockSupport`
  it preserves every block support when `g` and `g⁻¹` are block diagonal, which holds for
  the matrix of a standard Levi element (`matrixUnit_mem_diagBlocks`,
  `matrixUnit_inv_mem_diagBlocks`).

## The adjoint involution

- `adjoint_mem_layerBlocks`: the adjoint involution `C.adjoint` preserves each layer. In
  antidiagonal coordinates it sends the entry `(i, j)` at the factor `w̄` to the entry
  `(j.rev, i.rev)` at `w`, and reversing coordinates reverses the block shape, which keeps
  block distances.
- `skewSubmodule`: the skew-adjoint matrices `X* = -X` (`mem_skewSubmodule`); `skewLayer P k`
  is the intersection with `layerBlocks P k`.
- `adjoint_conjLinear`: for a similitude `x` with matrix `g` and multiplier `μ`, so that
  `g g* = μ`, the adjoint of `g Y g⁻¹` is `g Y* g⁻¹`. Indeed `g* = g⁻¹ μ` and
  `(g⁻¹)* = μ⁻¹ g`, and the scalar `μ` is central.
