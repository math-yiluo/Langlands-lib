# The long Weyl element on the open cell

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockOpenCellIdentity`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockOpenCellIdentity`. It states no `Prop`-valued
statement. `N = r + t + 2`, `w₀` is the long Weyl element `weylLong`, `w` is Shahidi's block Weyl
representative `openCellWeyl ℂ r t` and `u'(X)` the exchanged radical `openCellUnipotent ℂ r t X`.

- `swapBlockEquiv_symm_of_lt`, `swapBlockEquiv_symm_of_le`: the block coordinates
  `(t + 1, r + 1)` of a position of `Fin N`.
- `weylLong_submatrix`: with rows in the coordinates `(r + 1, t + 1)` and columns in `(t + 1, r + 1)`,
  `w₀ = [[0, w_(r+1)], [w_(t+1), 0]]`.
- `weylLong_mul_blockElement`: `w₀ · diag(A, D) u'(X) = diag(w_(r+1) D, w_(t+1) A) · w u'(X)`, by block
  multiplication with `ComplexTwoBlockUnipotentMeasure.blockElement_val` and
  `OpenCell.openCell_submatrix`.
- `sum_superdiagonal_swap`, `sum_superdiagonal_blockElement`, `sum_superdiagonal_openCellUnipotent`:
  the sum of the superdiagonal entries of `diag(A, D) u'(X)` is the sum for `A`, plus `X_(t,0)`,
  plus the sum for `D` (the last row of the unipotent `A` is a unit row); for `u'(X)` it is
  `X_(t,0)`.
- `complexScaledCharacter_neg`: `ψ_(-a)(x) = conj ψ_a(x)`.
- `complexWhittakerCharacter_blockElement`: the generic character of `diag(A, D) u'(X)` is
  `θ(A) θ(D) ψ_a(X_(t,0))`.

These are block-matrix computations; no literature result is formalized.
