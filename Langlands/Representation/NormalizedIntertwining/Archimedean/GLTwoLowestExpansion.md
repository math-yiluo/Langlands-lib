# Fourier coefficients of the lowest weight vector along the left rotations

Let `E = lowestVector t k` be the function `E(g) = |det g|^{t - k/2} (det g)^k (g₂₂ - i g₂₁)^{-k}` on `GL_2(ℝ)` from the module `GLTwoLowestVector`, with `k = k' + 1 ≥ 1`. That module writes `E(r(θ) g)`, for the rotation `r(θ) = blockRotation 2 0 θ`, as

`detFactor t k g · (2e^{iθ})^k / (a e^{2iθ} + b)^k`,  `a = β - iτ`, `b = β + iτ`

(`lowestVector_rot_mul`), where `β = g₂₂ - i g₂₁` (`bottomEntry`), `τ = g₁₂ - i g₁₁` (`topEntry`) and `detFactor t k g = |det g|^{t - k/2} (det g)^k`. It also gives the mirrored form with `e^{-iθ}` and `a`, `b` exchanged (`lowestVector_rot_mul'`), and the identity `|β + iτ|² - |β - iτ|² = 4 det g` (`normSq_sub_normSq`). This module computes the Fourier coefficients

`blockFourierCoefficient 2 0 n E g = ∫₀^{2π} E(r(θ) g) e^{-inθ} dθ`

at the points `g = iw z` and `g = ε · iw z`. Here `iw z = [[Im z, -Re z], [0, 1]]` and `ε = diag(-1, 1)`. It also shows that the coefficients vanish on the other side for every `g`.

## Integrals over the circle

- `integral_exp_int_mul`: `∫₀^{2π} e^{inθ} dθ` is `2π` for `n = 0` and `0` otherwise.
- `integral_lowest_mode`: for `|a| < |b|` and `n = k + 2j`,
  `∫₀^{2π} (2e^{iθ})^k / (a e^{2iθ} + b)^k · e^{-inθ} dθ = 2π (2/b)^k C(j+k-1, k-1) (-a/b)^j`.
  The proof expands `(1 + (a/b) e^{2iθ})^{-k}` as the series `∑ₘ C(m+k-1, k-1) (-(a/b) e^{2iθ})^m` (Mathlib's `hasSum_choose_mul_geometric_of_norm_lt_one`, since `|a/b| < 1`). It integrates term by term with `intervalIntegral.hasSum_integral_of_dominated_convergence`, using the summable bound `|c| C(m+k-1, k-1) |a/b|^m` for a constant `c`, and evaluates each term with `integral_exp_int_mul`. Only the term `m = j` survives.
- `integral_lowest_mode_neg`: the same value for the mirrored integrand `(2e^{-iθ})^k / (a e^{-2iθ} + b)^k` at `n = -(k + 2j)`.

## The matrices `iw z` and `ε iw z`

- `bottomEntry_iw`, `topEntry_iw`, `det_iw`: for `Im z ≠ 0`, `β(iw z) = 1`, `τ(iw z) = -z` and `det(iw z) = Im z`.
- `detFactor_iw`: for `y = Im z > 0`, `detFactor t k (iw z) = y^{t + k/2}`.
- `epsUnit` is the matrix `ε = diag(-1, 1)` as a unit, with `coe_epsUnit`, `epsUnit_mul_self` (`ε² = 1`) and `det_epsUnit_mul` (`det(ε g) = -det g`).
- `bottomEntry_eps_iw`, `topEntry_eps_iw`, `detFactor_eps_iw`: `β(ε iw z) = 1`, `τ(ε iw z) = z` and `detFactor t k (ε iw z) = (-1)^k y^{t + k/2}`.

## Fourier coefficients of `E`

Write `y = Im z > 0`, `w = cayleyInv z = (1 + iz)/(1 - iz)` and `k = k' + 1`.

- `norm_one_add_I_mul_lt`: `|1 + iz| < |1 - iz|`.
- `blockFourierCoefficient_lowestVector_iw`: the coefficient of weight `k + 2j` of `E` at `iw z` equals
  `2π · y^{t + k/2} (1 + w)^k · C(j+k', k') (-w)^j`.
  Here `a = 1 + iz` and `b = 1 - iz`, so `2/b = 1 + w` (`one_add_cayleyInv`) and `a/b = w`.
- `blockFourierCoefficient_lowestVector_eps_iw`: the coefficient of weight `-(k + 2j)` of `E` at `ε iw z` equals
  `2π · (-1)^k y^{t + k/2} (1 + w)^k · C(j+k', k') (-w)^j`.
- `blockFourierCoefficient_lowestVector_of_det_pos`: if `det g > 0` and `n < k`, the coefficient of weight `n` of `E` at `g` is `0`. By `normSq_sub_normSq`, `|a| < |b|`, and the expansion of the integrand only contains the weights `k + 2j` with `j ≥ 0` (`integral_coeff_eq_zero` in `GLTwoLowestVector`).
- `blockFourierCoefficient_lowestVector_of_det_neg`: if `det g < 0` and `n > -k`, the coefficient of weight `n` of `E` at `g` is `0`. This uses the mirrored form and `integral_coeff_neg_eq_zero`.

The binomial coefficient `C(j+k', k')` is `C(j+k-1, k-1)`. In classical terms, `E` restricted to `GL_2(ℝ)⁺` is a lowest weight vector of weight `k`, and the coefficients above are those of its expansion along `SO(2)` acting on the left.
