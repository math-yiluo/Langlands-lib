# Weighted ℓ¹ norms of power series

For a polyradius `r : σ → ℝ≥0` and a formal power series `F = ∑ a_d X^d` over `ℂ` in finitely
many variables, `pnorm r F = ∑ |a_d| r^d` is a value in `[0, ∞]`. The weight of a monomial is
`monoWeight r d = r^d`.

## Main results

- `pnorm_add_le`, `pnorm_sub_le`, `pnorm_sum_le`, `pnorm_smul`: subadditivity and homogeneity.
- `pnorm_mul_le`, `pnorm_pow_le`: submultiplicativity. The proof writes the product's
  coefficients as antidiagonal sums (`ennreal_tsum_mul_tsum_eq_tsum_sum_antidiagonal`).
- `pnorm_mono`: monotonicity in the radii.
- `pnorm_le_mul_of_coeff_eq_zero`: let `t ≤ 1` and let every monomial of `F` involve a
  variable of a finite set `S`. If the new radii `r'` are at most `t` times the radii `r` on
  the variables of `S` and at most `r` on the other variables, then
  `pnorm r' F ≤ t * pnorm r F`.

These norms measure convergence in `Basic` and drive the contraction estimates of Weierstrass
division in `Division`.
