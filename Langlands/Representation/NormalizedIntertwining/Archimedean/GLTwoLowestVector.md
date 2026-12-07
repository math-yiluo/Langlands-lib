# An explicit vector of a discrete series of `GL_2(ℝ)` in the real principal series

For `t ∈ ℂ` and `k ∈ ℕ` this module studies the function

`E(g) = |det g|^{t - k/2} (det g)^k (g₂₂ - i g₂₁)^{-k}`

on `GL_2(ℝ)` (`lowestVector t k`). Its formula on all real `2 × 2` matrices is `lowestFormula t k`, with `bottomEntry y = y₂₂ - i y₂₁` and `topEntry y = y₁₂ - i y₁₁` (the Lean indices are `0, 1`). Since `|det g|^{t-k/2} (det g)^k = sgn(det g)^k |det g|^{t+k/2}`, this is the classical vector of weight `k` in the induced model of the discrete series of lowest weight `k` (see, for example, Bump, *Automorphic Forms and Representations*, Chapter 2). The module proves the properties of `E` used later: its transformation law, its weights under the rotations on both sides, its right derivatives, and its membership in the Library's real standard module.

## Smoothness

`bottomEntry y ≠ 0` when `det y ≠ 0` (`bottomEntry_ne_zero`), because the real and imaginary parts are the entries of the second row. `contDiffAt_lowestFormula` shows that the formula is smooth near every invertible matrix. Hence `E` is smooth on `GL_2(ℝ)` (`contMDiff_lowestVector`).

## Principal series and standard module

- `lowestFormula_diag_mul`: for `a = diag(a₁, a₂)` and `u` upper unipotent,
  `E(a u g) = (a₁/|a₁|)^k |a₁|^{t + k/2} |a₂|^{t - k/2} E(g)`. The bottom row of `a u g` is `a₂` times that of `g`, and `det(a u g) = a₁ a₂ det g`.
- `lowestVector_mem_principalSeries`: if `d : ComplexCharacterData` has `d.exponent = t` and `k = |d.weight| + 1`, then `E` lies in `principalSeries ℝ 2 (realPositionCharacter [RealBlock.induced d])`. The position characters are `realInducedFirstCharacter d` and `realInducedSecondCharacter d`. Together with the half-sum shifts `|a₁|^{1/2}`, `|a₂|^{-1/2}` of `principalSeriesCharacter`, they give exactly the factor above.
- `lowestVector_mem_realStandardModule`: under the same hypotheses `E ∈ realStandardModule 2 [RealBlock.induced d]`. This combines the previous item with the vanishing of Fourier coefficients below.

## Rotations

`rot_val` writes `r(θ) = blockRotation 2 0 θ` as the matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`; `det_rot` gives `det r(θ) = 1`.

- Right rotations: `bottomEntry (y r(θ)) = e^{-iθ} bottomEntry y` (`bottomEntry_mul_rot`). Hence `E(g r(θ)) = e^{ikθ} E(g)` (`lowestVector_mul_rot`): `E` has weight `k`.
- Left rotations: `bottomEntry (r(θ) y) = cos θ · bottomEntry y + sin θ · topEntry y` (`bottomEntry_rot_mul`). With `u = bottomEntry g`, `v = topEntry g` and `w = e^{iθ}`,
  `u cos θ + v sin θ = ((u - iv) w² + (u + iv)) / (2w) = ((u + iv) w⁻² + (u - iv)) / (2w⁻¹)`
  (`cos_mul_add_sin_mul`, `cos_mul_add_sin_mul'`). Therefore `E(r(θ) g)` equals `detFactor t k g · (2w)^k / ((u - iv) w² + (u + iv))^k`, and the analogous expression in `w⁻¹` (`lowestVector_rot_mul`, `lowestVector_rot_mul'`). Here `detFactor t k g = |det g|^{t-k/2} (det g)^k`.
- `normSq_sub_normSq`: `|u + iv|² - |u - iv|² = 4 det g`.

## Vanishing Fourier coefficients

- `integral_pow_div_eq_zero`: if `|a| < |b|` and `j, k ∈ ℕ`, then `∫₀^{2π} e^{i(j+1)θ} / (a e^{2iθ} + b)^k dθ = 0`. This is Cauchy's theorem (`Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable`) for `z^j / (a z² + b)^k` on the unit circle. That function is holomorphic on the closed unit disk because `|a z²| ≤ |a| < |b|`. `integral_pow_div_neg_eq_zero` is the same statement for `e^{-iθ}`, obtained by the substitution `θ ↦ -θ` and periodicity.
- `integral_coeff_eq_zero`, `integral_coeff_neg_eq_zero`: multiplying by `e^{-inθ}`, the Fourier coefficient of `(2e^{iθ})^k / (a e^{2iθ} + b)^k` vanishes for `n < k`. The Fourier coefficient of `(2e^{-iθ})^k / (a e^{-2iθ} + b)^k` vanishes for `n > -k`.
- `blockFourierCoefficient_lowestVector`: for `|n| < k`, `blockFourierCoefficient 2 0 n E g = 0` for every `g`. If `det g > 0` then `|u - iv| < |u + iv|` and the first formula for `E(r(θ) g)` applies. If `det g < 0` the second applies.

## Right derivatives

`rightDerivative_lowestVector_eq_fderiv` identifies the Library's right derivative `R(X) E (g)` with the derivative of `lowestFormula` at `g` in the direction `gX`. `det_line` and `bottomEntry_line` give `det(g + s gX) = det g · (1 + s tr X + s² det X)` and `bottomEntry(g + s gX) = bottomEntry g + s bottomEntry(gX)`. `hasDerivAt_lowestModel` differentiates the resulting one-variable model at `0`.

- `rightDerivative_lowestVector`: `R(X) E (g) = ((t + k/2) tr X - k · bottomEntry(gX) / bottomEntry(g)) E(g)` for every real `2 × 2` matrix `X`.
- `isHoloEigen_lowestVector`: `2 R(E₁₁) E + 2i R(E₁₂) E = (2t + k) E` on all of `GL_2(ℝ)`, i.e. `IsHoloEigen (2t + k) E` in the sense of the module `GLTwoHolomorphicCoordinate`. Here `bottomEntry(g E₁₁) = -i g₂₁` and `bottomEntry(g E₁₂) = g₂₁`.
- `rightDerivative_one_lowestVector`: `R(1) E = 2t E`.
