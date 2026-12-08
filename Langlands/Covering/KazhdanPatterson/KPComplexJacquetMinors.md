# Minors of the last rows on the open cell

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`), used to bound polynomial weights in the Jacquet
integral (module `KPComplexJacquetIntegrability`).

For `a, b : Fin r`, `minorFn a b g` is the determinant of the `(a+1) × (a+1)` submatrix of `g` on the
last `a + 1` rows (listed in reverse order by `rowRev a`) and the columns `0, …, a - 1, b`
(`colSel a b`).

- `weylLong_mul_apply`: `(w₀ A)_{pq} = A_{rev p, q}`.
- `minorFn_weylLong_unipMat`: for `a ≤ b`, `minorFn a b (w₀ n(x)) = n(x)_{ab}`. The submatrix of
  `n(x)` on the rows `0, …, a` and the columns `0, …, a - 1, b` is upper triangular with diagonal
  `1, …, 1, n(x)_{ab}`.
- `minorFn_iwasawa`: `minorFn a b (diag(α) u g) = (∏_{i ≤ a} α_{rev i}) · minorFn a b g` for `u`
  upper unipotent. Left multiplication by an upper triangular matrix acts on the last `a + 1` rows
  through its lower right `(a+1) × (a+1)` block, whose determinant is the product of the last
  `a + 1` diagonal entries.

So a coordinate `x_{ab}` of the open cell is the restriction of a function on `GL_r(ℂ)` with a
known covariance under the Borel subgroup.
