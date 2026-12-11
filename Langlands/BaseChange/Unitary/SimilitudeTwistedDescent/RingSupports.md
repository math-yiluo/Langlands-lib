# Support submodules of the matrix algebra over a commutative multiplier ring

Let `C` be a similitude model over a commutative ring `S` (the multiplier ring), with matrix
algebra `R = ∏_w M_n(B_w)`, and let `P` be a standard Levi shape. `R` is an `S`-module
through the scalar matrices; `ring_smul_entry` records that `s • A` has entries
`scalar(s)_w · A_{w,i,j}`.

This module carries the block-support bookkeeping of the module
`Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.Supports` over an arbitrary
commutative multiplier ring rather than a field. Every declaration carries the prefix `ring`,
and the proofs are the same. The case of interest is the upper model of an unramified
similitude datum, whose multiplier ring is the cyclic étale algebra `L` (a finite product of
fields). The lemmas on the off-block projection are omitted: the Library defines that
projection only over a field.

## Support submodules

- `ringSupportSubmodule Q`: the matrices whose entries vanish at every position `(w, i, j)`
  not satisfying the predicate `Q`. Lemmas: monotonicity, `ringSupportSubmodule_congr`,
  `ringSupportSubmodule_sup` (the sum of two support submodules is the support submodule of
  the union of the positions), `disjoint_ringSupportSubmodule`, and the top and bottom cases.
- `ringBlockSupport P T`: positions `(w, i, j)` whose blocks `(P.blockOf w i, P.blockOf w j)`
  satisfy `T w`. With `a` the block of the row and `b` the block of the column:
  - `ringDiagBlocks P`: `a = b` (block-diagonal matrices);
  - `ringUpperBlocks P k`: `a + k + 1 ≤ b` (block distance at least `k + 1` above the
    diagonal);
  - `ringLowerBlocks P`: `b < a` (strictly below the diagonal blocks);
  - `ringLayerBlocks P k`: `b = a + k + 1` (block distance exactly `k + 1`).
- `ringBlockSupport_sup`, `ringBlockSupport_congr`, `disjoint_ringBlockSupport`,
  `ringBlockSupport_eq_top`, `ringBlockSupport_eq_bot` transfer the lattice lemmas to block
  supports.
- `ring_length_blocks_le`: a block shape of `n` has at most `n` blocks (all blocks are
  nonempty).
- `ringDiagBlocks_sup_offBlocks` and `disjoint_ringDiagBlocks_offBlocks`: `R` is the direct
  sum of the block-diagonal part and of the strictly upper and strictly lower parts, which are
  disjoint (`disjoint_ringUpperBlocks_ringLowerBlocks`). `ringUpperBlocks_le_offBlocks` and
  `ringLowerBlocks_le_offBlocks` place both off-diagonal parts in the matrices with no entries
  in diagonal blocks.
- `ringUpperBlocks_eq_layer_sup`, `disjoint_ringLayerBlocks_ringUpperBlocks`: the blocks at
  distance at least `k + 1` are the direct sum of the layer at distance `k + 1` and the blocks
  at distance at least `k + 2`; `ringUpperBlocks_eq_bot`: nothing lies at distance more than
  `n`; `ringLayerBlocks_le_ringUpperBlocks`.

## Conjugation

- `mul_mem_ringBlockSupport`: `a X b` lies in every block support containing `X` when `a` and
  `b` are block diagonal, since the entries of `a X b` at a pair of blocks only involve the
  entries of `X` at the same pair of blocks.
- `ringConjLinear g`: the `S`-linear map `Y ↦ g Y g⁻¹` for a unit `g` of `R`, with
  `ringConjLinear_apply`, `ringConjLinear_mul`, `ringConjLinear_one`. By
  `ringConjLinear_mem_ringBlockSupport` it preserves every block support when `g` and `g⁻¹`
  are block diagonal, which holds for the matrix of a standard Levi element
  (`matrixUnit_mem_ringDiagBlocks`, `matrixUnit_inv_mem_ringDiagBlocks`).

## The adjoint involution

- `adjoint_mem_ringLayerBlocks`: the adjoint involution `C.adjoint` preserves each layer. In
  antidiagonal coordinates it sends the entry `(i, j)` at the factor `w̄` to the entry
  `(j.rev, i.rev)` at `w`, and reversing coordinates reverses the block shape, which keeps
  block distances.
- `ringSkewSubmodule`: the skew-adjoint matrices `X* = -X` (`mem_ringSkewSubmodule`);
  `ringSkewLayer P k` is the intersection with `ringLayerBlocks P k`.
- `adjoint_ringConjLinear`: for a similitude `x` with matrix `g` and multiplier `μ ∈ Sˣ`, so
  that `g g* = μ`, the adjoint of `g Y g⁻¹` is `g Y* g⁻¹`. Indeed `g* = g⁻¹ μ` and
  `(g⁻¹)* = μ⁻¹ g`, where `μ⁻¹` is the inverse in the unit group of `S`, and the scalars are
  central.
