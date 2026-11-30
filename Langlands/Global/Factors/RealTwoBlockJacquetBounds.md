# Height and modulus bounds on the real open cell

Module `Langlands.Global.Factors.RealTwoBlockJacquetBounds`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. `realMatrixHeight g = Σ_{i,j} (g_{ij}² + (g⁻¹)_{ij}²)` is the height of
`RealLocalWhittakerModel`. Write `w = openCellWeyl ℝ r t`, `u'(X) = openCellUnipotent ℝ r t X` and
`S(X) = Σ_{i,j} X_{ij}²`.

## Heights

- `realMatrixHeight_mul_unitary`, `realMatrixHeight_bpart`: the height is invariant under right
  orthogonal translation, so `realMatrixHeight(bpart g) = realMatrixHeight(g)`.
- `sum_sq_sub_le`, `realMatrixHeight_le_of_entries`: the height of a matrix whose entries and inverse
  entries are among those of `M` is at most the height of `M`.
- `realMatrixHeight_leviProjection_le`, `realMatrixHeight_leviOf_le`: each block of `leviOf g` has
  height at most `realMatrixHeight(g)`. The inverse of a parabolic element has the inverse blocks.

## The open cell

- `openCellWeyl_mem_unitaryCompact`: `w` is orthogonal.
- `sum_sq_one_apply`, `sum_sq_submatrix_equiv`, `sum_sq_fromBlocks_unipotent`,
  `sum_sq_openCellUnipotent`: the sum of squares of the entries of `u'(X)` is `N + S(X)`.
- `openCellUnipotent_inv`: `u'(X)⁻¹ = u'(-X)`.
- `realMatrixHeight_openCell`: `height(w u'(X)) = 2(N + S(X))`.
- `leviModulus_leviOf_openCell_le`: `δ_P(leviOf(w u'(X))) ≤ (1 + S(X))^(-N/2)`. The proof writes
  `w u'(X) = bpart · kpart` with second Levi block `m₂`. The lemmas of `ArchimedeanTwoBlockOpenCell`
  give `δ_P = |det m₂|^(-N)` (`leviModulus_openCell`), `|det m₂|² = det(I + X Xᵀ)`
  (`norm_det_levi_one_sq`) and `1 + S(X) ≤ det(I + X Xᵀ)` (`one_add_sum_norm_sq_le_det`).

These estimates give the absolute convergence of the local Jacquet integral for `Re s` large
(module `RealTwoBlockJacquetContinuation`), the property used in Shahidi, *On certain L-functions*,
Amer. J. Math. 103 (1981), proof of Theorem 5.1, p. 352 (PDF p. 57). The formalization is internal.
