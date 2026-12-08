# Principal-series functions on the open cell in unipotent coordinates

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`); namespace `Langlands.KazhdanPatterson.SeminormBound`.

## Coordinates

- `unip x` is the upper unipotent element of `GL_r(ℂ)` with coordinates `x : Coord r → ℂ`
  (the inverse of the inversion coordinates of `Fin.revPerm`); `unip_val`: its matrix is
  `unipMat x`.
- `matOf v` is the strictly upper triangular matrix with entries `v`, `coordsOf A` reads the
  strictly upper entries of `A`, and `matOf_coordsOf` inverts it on strictly upper triangular
  matrices. `unipMat_eq`: `unipMat x = 1 + matOf x`.
- `matOfCLM` is `matOf` as a continuous real-linear map; `hasFDerivAt_unipMat`: the derivative of
  `x ↦ unipMat x` is `matOfCLM`.

## The open-cell picture

- `permutation_revPerm_inv`: the inverse of the permutation matrix of the reversal is
  `weylLong r ℂ`.
- `nPic f x = f (weylLong r ℂ * unip x)` is the function `f` on the open cell, in the coordinates
  of the upper unipotent group. `kpComplexCoordinateJacquetIntegrand_eq_nPic`: the integrand of
  `kpComplexCoordinateJacquetIntegral f` is `ē(∑ adjacent coordinates) · nPic f x`.
- `nPic_eq_unitsExtension` writes `nPic f x` through the extension `unitsExtension f` of `f` to all
  matrices. For smooth `f`, `hasFDerivAt_nPic`, `differentiable_nPic` and `fderiv_nPic_apply`
  compute its derivative: `D(nPic f)(x)[v] = D(unitsExtension f)(w₀ n(x))[w₀ · matOf v]`.
