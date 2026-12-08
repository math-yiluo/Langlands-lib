# Integrability of polynomial weights in the Jacquet integral

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`). The main result, `integrable_mul_nPic`, says that
for `F` in the principal series of `kpComplexCharacterFamily k s` on `GL_{n+1}(ℂ)` and a polynomial
`p` of weight at most `W` in the coordinates and their conjugates, `x ↦ p(x) · F(w₀ n(x))` is
integrable as soon as `Re(s_i - s_{i+1}) > W/2` for all adjacent `i` (`IsDeep (W/2) s`).

## Norm covariance and the spherical majorant

`NormCov t f` says `‖f(diag(α) u x)‖ = ∏_l ‖α_l‖^{2(t_l + (r-1)/2 - l)} ‖f x‖` for all `α`,
upper unipotent `u` and `x`.

- `normCov_of_mem_principalSeries`: a principal-series function of a phase-power family with
  exponents `e` has `NormCov (Re e)` (Library
  `ComplexPartialJacquet.norm_principalSeriesCharacter`).
- `normCov_sphericalMajorant`, `sphericalMajorant_unitary'`: the Library's
  `ComplexJacquetChamberConvergence.sphericalMajorant r t` has `NormCov t` and is `1` on `U(r)`.
- `norm_le_sphericalMajorant_of_normCov`: if `NormCov t f` and `‖f‖ ≤ C` on `U(r)`, then
  `‖f x‖ ≤ C ‖sphericalMajorant r t x‖` everywhere (Iwasawa decomposition).

## Minors

`minorProduct l F` multiplies `F` by the minors `minorFn` (or their conjugates) attached to the
entries of a list `l` of coordinates with flags.

- `NormCov.minor`, `normCov_minorProduct`: multiplying by the minor at `(a, b)` shifts the exponent
  by `½ lastIndicator a` (`lastIndicator a l = 1` for the last `a + 1` indices `l`); for a list the
  shift is `monoShift l` (by `minorFn_iwasawa` and `prod_norm_rowRev`).
- `coordFun_eq_minorFn`, `monoFun_mul_nPic`: on the open cell a monomial times `nPic F` is
  `nPic (minorProduct l F)` (by `minorFn_weylLong_unipMat`).
- `monoShift_succ_sub_le`: the shift increases with the index, by at most `½ · length l` between
  adjacent indices; `length_le_monoWeight`: the length of a monomial is at most its weight.

## Integrability

- `coordMeasure r` is the measure `kpComplexCoordinateMeasure (Coord r)` of the Jacquet integral;
  `continuous_unip`, `continuous_nPic`.
- `integrable_nPic_sphericalMajorant`: for strictly dominant real exponents `t`, the spherical
  majorant on the open cell is integrable. This is
  `integrable_kpComplexCoordinateJacquetIntegrand` of `KPComplexJacquetOpenCellBridge` applied to
  the radial characters.
- `integrable_mul_nPic`: by linearity it suffices to treat a monomial `monoFun l` of weight at
  most `W`. Then `monoFun l · nPic F = nPic (minorProduct l F)`, which has `NormCov` with exponent
  `Re s + monoShift l` and is bounded on `U(n+1)`, hence is dominated by the spherical majorant of
  that exponent. The exponent is strictly dominant, because
  `monoShift l (i+1) - monoShift l i ≤ W/2 < Re(s_i - s_{i+1})`.
