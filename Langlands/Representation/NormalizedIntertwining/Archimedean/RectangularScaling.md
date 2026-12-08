# Haar measure on rectangular matrices over `ℝ` and `ℂ` under `X ↦ u X a`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.RectangularScaling`, for an
`RCLike` field `F` and `d = dim_ℝ F`.

- `abs_algebraNorm_real`: `|N_{F/ℝ}(z)| = ‖z‖^d`.
- `mulMulReal u a` is the `ℝ`-linear map `X ↦ u X a` on `α × ν` matrices, and
  `det_mulMulReal`: its real determinant is `N_{F/ℝ}(det u)^{|ν|} N_{F/ℝ}(det a)^{|α|}`, from
  the Library's `LinearHaarScaling.det_restrictScalars_mul_mul` and the norm of `F` over `ℝ`.
- `map_mulMulReal_addHaar`: for invertible `u` and `a`, the image of an additive Haar measure
  on the rectangular matrices under `X ↦ u X a` is the measure multiplied by
  `(‖det u‖^{d |ν|} ‖det a‖^{d |α|})⁻¹` (`Measure.map_linearMap_addHaar_eq_smul_addHaar`).
