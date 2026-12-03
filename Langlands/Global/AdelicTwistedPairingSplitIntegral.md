# Exponential integrals over the relative split component

Module `Langlands.Global.AdelicTwistedPairingSplitIntegral`.

In the convergence of Lapid's twisted integrals (Lapid, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, 2011, §5.2, p.320), the integral over
`Q(F) \ G(𝔸)¹` is reduced, in Iwasawa coordinates `n b m k`, to an integral over the positive
split component `A_Q` of the Levi subgroup, more precisely over `B = A_Q ∩ G(𝔸)¹`, against
`δ_Q(b)^{-1} db`. On the support of the cut-off the coroot coordinates of `b` lie in a translated
positive orthant, and the integrand is bounded by an exponential in these coordinates. This module
proves that such integrals are finite once the exponents are negative enough.

## Real integrals over a translated orthant

These statements are in the namespace `Langlands.Global`.

* `abs_le_add_two_abs_of_lt`: for `t > c`, `|t| ≤ t + 2|c|`.
* `integrable_orthant_exp`: on `ℝ^I` (`I` finite) the product of the functions
  `x_i ↦ 1_{x_i > c_i} e^{t_i x_i}` is integrable when every `t_i` is negative (Mathlib's
  `Integrable.fintype_prod` and `integrableOn_exp_mul_Ioi`).
* `lintegral_orthant_exp_lt_top`: for `t_i < 0`, `∫_{x_i > c_i} e^{∑ t_i x_i} dx < ∞`.
* `lintegral_orthant_exp_abs_lt_top`: for `k_i ≥ 0` and `s_i + k_i < 0`,
  `∫_{x_i > c_i} e^{∑ (s_i x_i + k_i |x_i|)} dx < ∞`. On the orthant the first item gives
  `k_i |x_i| ≤ k_i x_i + 2 k_i |c_i|`, which reduces the claim to the previous item with
  `t_i = s_i + k_i`.

## The relative split component

These statements are in the namespace `Langlands.Global.StandardParabolicFamily`, for a standard
parabolic subgroup `P = P_J` of a standard parabolic family. The relative positive split component
`B = relativePositiveSubgroup` carries the coroot coordinates `relativeSplitCoordinatesEquiv`,
`b ↦ x(b) ∈ ℝ^{Δ_P}`, for which `H_P(b) = ∑_α x_α(b) α̌_P` (Library `relativeCorootHaar`).

* `relativeSplitDensityCoefficient J α`: the real number `d_α = Re ⟨−2ρ_P, α̌_P⟩`, the real part of
  `corootValue J (−modulusParameter) α`.
* `relativeSplitCoordinateDensity_eq`: the modular density `δ_P^{-1}` at the split point with
  coordinates `x` is `exp (∑_α x_α d_α)`. Indeed `δ_P^{-1}(m) = |m^{−2ρ_P}| = e^{Re ⟨−2ρ_P, H_P(m)⟩}`
  (`inverseModulus`, `parameterPower`), and `H_P(b) = ∑_α x_α α̌_P`.
* `lintegral_relativePositive_lt_top`: let `da` be any Haar measure on `B` and `Φ ≥ 0` a function on
  `B` that vanishes unless `x_α(b) > c_α` for all `α` and is at most
  `C exp (∑_α (s_α x_α + k_α |x_α|))` there. If `k_α ≥ 0` and `s_α + k_α + |d_α| < 0` for every
  `α`, then `∫_B Φ(b) δ_P(b)^{-1} db < ∞`. The Library theorem
  `exists_measurePreserving_relativeSplitCoordinatesEquiv` identifies `da` with a positive multiple
  of Lebesgue measure in the coordinates `x`; by the previous item the density contributes
  `e^{∑ x_α d_α} ≤ e^{∑ |d_α| |x_α|}`, and the claim follows from
  `lintegral_orthant_exp_abs_lt_top` with `k_α + |d_α|` in place of `k_α`.

No measurability of `Φ` is needed, since only an upper bound of its lintegral is asserted.
