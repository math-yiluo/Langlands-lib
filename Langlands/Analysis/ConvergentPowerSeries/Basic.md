# Convergent power series over ℂ

`IsConvergent F` says that the formal power series `F` over `ℂ`, in a finite set of variables `σ`,
has finite weighted norm `pnorm r F` for some polyradius `r` with positive entries. This is the
usual definition of a convergent power series (germ of a holomorphic function at the origin).

## Main results

- `IsConvergent.add`, `IsConvergent.mul`, `IsConvergent.neg`, `isConvergent_C`,
  `isConvergent_X`: convergent series form a subalgebra. `convergentSubalgebra σ` is that
  `ℂ`-subalgebra of `MvPowerSeries σ ℂ`, with `mem_convergentSubalgebra`.
- `IsConvergent.inv`: a convergent series with nonzero constant term has a convergent inverse.
  With `c` the constant coefficient of `F` and `B = 1 - C(c⁻¹) F`, the series `B` has zero
  constant coefficient, so shrinking the radii makes `pnorm r B < 1`. Then
  `F⁻¹ = C(c⁻¹) (1 - B)⁻¹`, and the geometric series `Σ Bʲ` bounds `(1 - B)⁻¹`
  (`pnorm_inv_one_sub_le`). (If the constant coefficient is zero, `F⁻¹ = 0` by Mathlib's
  convention, which is convergent.)
- `isUnit_iff_constantCoeff_ne_zero` and the `IsLocalRing` instance: the ring of convergent
  power series is local, and `mem_maximalIdeal_iff` identifies its maximal ideal with the series
  without constant term.
