# Block geometry of the open cell at a real or complex place

Module `Langlands.Global.Factors.ArchimedeanTwoBlockOpenCell`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell`. It states no `Prop`-valued
statement. It proves lemmas for any `RCLike K` (so `K = ℝ` or `ℂ`) about the definitions of
[CuspidalPairEisensteinArchimedeanLocalJacquetStatement](CuspidalPairEisensteinArchimedeanLocalJacquetStatement.md):
the two-block shape `blockShape r t` of `GL_N(K)`, `N = r + t + 2`, with blocks of sizes
`n₁ = r + 1` and `n₂ = t + 1`, Shahidi's block Weyl representative `openCellWeyl K r t` and the
exchanged radical `openCellUnipotent K r t X`, `X ∈ M_(n₂ × n₁)(K)`.

## Block coordinates

- `blockEquiv r t : Fin n₁ ⊕ Fin n₂ ≃ Fin N` lists the first block first, and
  `swapBlockEquiv r t : Fin n₂ ⊕ Fin n₁ ≃ Fin N` lists a block of size `n₂` first. The value
  lemmas `blockEquiv_inl_val`, … record the positions `i`, `n₁ + j`, `j`, `n₂ + i`.
- `blockShape_index_zero`, `blockShape_index_one`: the Library's block numbering of
  `blockShape r t` is `blockEquiv r t`. `sum_blockEquiv`, `prod_blockEquiv` split sums and products
  over `Fin N` into the two blocks.
- `levi₁ m`, `levi₂ m` are the two blocks of a Levi element `m`, as elements of `GL_(r+1)(K)` and
  `GL_(t+1)(K)`.
- `leviEmbedding_submatrix`, `leviEmbedding_val`: in block coordinates the Levi embedding is
  `fromBlocks (levi₁ m) 0 0 (levi₂ m)`.
- `mem_parabolic_iff`: `g` lies in the parabolic `P` exactly when its lower left `n₂ × n₁` block
  vanishes. `parabolic_submatrix`: for `p ∈ P`, `p = [[m₁, *], [0, m₂]]` in block coordinates, with
  `(m₁, m₂)` its Levi projection; `det_parabolic`: `det p = det m₁ · det m₂`.

## The open cell

- `openCellWeyl_submatrix`, `openCellWeyl_val`: with rows in the coordinates `(n₁, n₂)` and
  columns in the coordinates `(n₂, n₁)`, `w = [[0, I_(n₁)], [I_(n₂), 0]]`.
- `openCellUnipotent_val`, `openCellUnipotent_submatrix`: in the coordinates `(n₂, n₁)` on both
  sides, `u'(X) = [[I_(n₂), X], [0, I_(n₁)]]`.
- `openCell_submatrix`: `w u'(X) = [[0, I_(n₁)], [I_(n₂), X]]` (rows `(n₁, n₂)`, columns
  `(n₂, n₁)`).
- `lowerUnipotent X` is `n̄(X) = [[I_(n₁), 0], [X, I_(n₂)]]` in the coordinates `(n₁, n₂)`, and
  `openCellWeyl_mul_openCellUnipotent` is the identity `w u'(X) = n̄(X) w`.

## The Levi part of a factorization of the open cell

Let `w u'(X) = p k` with `p ∈ P(K)` and `k` in the unitary group, and let `m₁`, `m₂` be the
diagonal blocks of `p`.

- `levi_one_mul_conjTranspose`: `m₂ m₂* = I + X X*`. Write `k` in block coordinates (rows
  `(n₁, n₂)`, columns `(n₂, n₁)`) with blocks `k₂₁`, `k₂₂` in the last `n₂` rows. Comparing the
  last `n₂` rows of `p k` and of `w u'(X)` gives `m₂ k₂₁ = I` and `m₂ k₂₂ = X`. The last `n₂` rows of
  the unitary `k` are orthonormal: `k₂₁ k₂₁* + k₂₂ k₂₂* = I`. Hence
  `m₂ m₂* = (m₂ k₂₁)(m₂ k₂₁)* + (m₂ k₂₂)(m₂ k₂₂)* = I + X X*`.
- `norm_det_unitary`, `norm_det_openCell`: unitary matrices and `w u'(X)` have determinant of
  norm `1` (`w` is unitary and `det u'(X) = 1`). So `norm_det_levi_mul`: `‖det m₁‖ ‖det m₂‖ = 1`.
- `norm_det_levi_one_sq`: `‖det m₂‖² = ‖det(I + X X*)‖`.
- `leviModulus_openCell`: `δ_P(m) = ‖det m₁‖^([K:ℝ] n₂) / ‖det m₂‖^([K:ℝ] n₁)
  = ‖det m₂‖^(-[K:ℝ] N)`.

## A lower bound for `det(I + X X*)`

`one_add_sum_norm_sq_le_det`: `1 + ∑_(i,j) ‖X_ij‖² ≤ ‖det(I + X X*)‖`. The matrix `X X*` is
positive semidefinite with eigenvalues `λ_i ≥ 0` (Mathlib's
`Matrix.PosSemidef.eigenvalues_nonneg`). Its spectral decomposition
(`Matrix.IsHermitian.spectral_theorem`) gives `det(I + X X*) = ∏ (1 + λ_i)`, and
`∏ (1 + λ_i) ≥ 1 + ∑ λ_i = 1 + tr(X X*) = 1 + ∑ ‖X_ij‖²`
(`Matrix.IsHermitian.trace_eq_sum_eigenvalues`).

## Provenance

These are elementary block-matrix computations for the objects defined in the statement module.
They are internal to the Library: they are proved directly here and formalize no result from
the literature.
