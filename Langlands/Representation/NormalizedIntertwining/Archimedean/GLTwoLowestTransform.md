# Holomorphic vectors as Fourier transforms of the lowest weight vector

Let `k = k' + 1 ≥ 1`, `t ∈ ℂ`, and let `E = lowestVector t k` be the function `E(g) = |det g|^{t - k/2} (det g)^k (g₂₂ - i g₂₁)^{-k}` from `GLTwoLowestVector`. Write `Ê_n(g) = blockFourierCoefficient 2 0 n E g = ∫₀^{2π} E(r(θ) g) e^{-inθ} dθ` for its Fourier coefficients along left rotations. The main theorem, `exists_lowestTransform`, says the following. Let `ψ` be a function on `GL_2(ℝ)` that

- is smooth,
- satisfies the Cauchy–Riemann condition `IsHoloEigen (2t + k) ψ`, that is `2 R(E₁₁) ψ + 2i R(E₁₂) ψ = (2t + k) ψ`,
- has central derivative `R(1) ψ = 2t ψ`,
- has right weight `k`: `ψ(g r(θ)) = e^{ikθ} ψ(g)`,
- has moderate growth: `‖ψ(g)‖ ≤ C · unitHeight(g)^N`.

Then there are `μ : ℤ → ℂ`, `K ∈ ℝ` and `q ∈ ℕ` with `‖μ(n)‖ ≤ K (1 + |n|)^q` for all `n`, such that for every `g ∈ GL_2(ℝ)`

`∑ₙ μ(n) Ê_n(g) / 2π = ψ(g)`

as a `HasSum` statement. The bound on `μ` and the series are exactly the hypothesis and the series of `exists_circleDistribution` in the module `CircleDistribution`, applied to `f = E`.

The function `E` itself satisfies all five conditions (`contMDiff_lowestVector`, `isHoloEigen_lowestVector`, `rightDerivative_one_lowestVector`, `lowestVector_mul_rot`). The theorem is the analytic core of the classical fact that a vector of moderate growth in the holomorphic picture of the discrete series with lowest `K`-type `k` is obtained from `E` by a distribution on `SO(2)` acting by left translation; the Fourier coefficients `μ(n)` describe that distribution.

## Positive scalars and the central derivative

- `posScalar s` is the scalar matrix `e^s · 1`, with `coe_posScalar` and `posScalar_zero`.
- `central_ode`: if `f` is smooth and `R(1) f = c f`, then `f(g e^s) = e^{cs} f(g)`. The function `h(s) = f(g e^s)` satisfies `h' = c h` because `d/ds (e^s g) = e^s g`, and `R(1)` is the derivative of the extension of `f` to all matrices in the direction `g` (`rightDerivative_eq_fderiv`). Then `e^{-cs} h(s)` has derivative `0` and is constant.

## The Iwasawa decomposition

`exists_iwasawa`: every `g` with `det g > 0` can be written `g = iw z · e^s · r(θ)` with `Im z > 0`. For `g = [[p, q], [r, u]]`, put `ζ = u + ir`, `ρ = |ζ|`, `θ = arg ζ`, `s = log ρ`, and `z = (-(p sin θ + q cos θ) + i (p cos θ - q sin θ))/ρ`. Then `Im z = det g / ρ² > 0`. The identity is checked entrywise.

## Transport along `A K`

- `blockFourierCoefficient_mul_rot`, `blockFourierCoefficient_mul_posScalar`: if `f(g r(θ)) = e^{iκθ} f(g)` (respectively `f(g e^s) = e^{cs} f(g)`), then every Fourier coefficient of `f` along left rotations transforms in the same way. The left and right actions commute, so the factor comes out of the integral.
- `hasSum_mul_rot`, `hasSum_mul_posScalar`: if `ψ` and `E` transform by the same character under right rotations, respectively under right multiplication by positive scalars, then the expansion `∑ₙ μ(n) Ê_n(g)/2π = ψ(g)` at `g` implies the expansion at `g r(θ)`, respectively at `g e^s`. For the scalars, both `ψ` and `E` satisfy `R(1) = 2t` and `central_ode` applies to each.

## The coefficient sequence

- `posMode k' j = k + 2j` and `negMode k' j = -(k + 2j)`, both injective (`posMode_injective`, `negMode_injective`), with `abs_posMode`, `abs_negMode`: `j ≤ |±(k + 2j)|`.
- `modeSeq k' ν⁺ ν⁻` is the sequence on `ℤ` with value `ν⁺(j)` at `k + 2j`, `ν⁻(j)` at `-(k + 2j)`, and `0` elsewhere (`modeSeq_posMode`, `modeSeq_negMode`, `modeSeq_eq_zero`).
- `norm_extend_le`: if `f : ℕ → ℤ` is injective with `j ≤ |f(j)|`, and `‖ν(j)‖ ≤ K (1 + j)^q` with `K ≥ 0`, then the extension of `ν` by zero along `f` is bounded by `K (1 + |n|)^q`.
- `choose_mul_ne_zero`, `norm_div_choose_le`: `C(j+k', k') (-1)^j ≠ 0`, and dividing by it does not increase the norm, since `C(j+k', k') ≥ 1`.
- `coeff_alg`, `value_alg`, `sign_alg`, `cast_two_pi`, `two_pi_ne_zero` are the field identities used below.

## Proof of `exists_lowestTransform`

1. Let `ψ'(x) = ψ(ε x)` with `ε = diag(-1, 1)`. It is smooth, its right derivatives are those of `ψ` at `ε x`, so it also satisfies `IsHoloEigen (2t + k)`, and it has moderate growth with constant `C · unitHeight(ε)^N` (`unitHeight_mul_le`, `nonneg_of_growth`).
2. `exists_diskCoefficients` (module `GLTwoDiskCoefficients`) applied to `ψ` and to `ψ'` gives polynomially bounded `c⁺`, `c⁻` with `∑ⱼ c^±(j) wʲ = y^{-(2t+k)/2} ψ^±(iw z) (1 + w)^{-k}` for `Im z = y > 0` and `w = cayleyInv z`, where `ψ⁺ = ψ` and `ψ⁻ = ψ'`.
3. Put `ν⁺(j) = c⁺(j) / (C(j+k', k') (-1)^j)`, `ν⁻(j) = (-1)^k c⁻(j) / (C(j+k', k') (-1)^j)` and `μ = modeSeq k' ν⁺ ν⁻`.
4. At `g = iw z` (`det = y > 0`): `Ê_n(iw z) = 0` for `n < k` (`blockFourierCoefficient_lowestVector_of_det_pos`). Every other `n` outside the range of `posMode` has `μ(n) = 0`. So the sum over `ℤ` reduces to the sum over `n = k + 2j` (`Function.Injective.hasSum_iff`). By `blockFourierCoefficient_lowestVector_iw` the `j`-th term equals `y^{t+k/2} (1 + w)^k c⁺(j) wʲ`. Multiplying the series of step 2 by `y^{t+k/2} (1 + w)^k` and using `y^{t+k/2} y^{-(2t+k)/2} = 1` gives the sum `ψ(iw z)`.
5. At `g = ε iw z` (`det = -y < 0`) the same argument applies with `negMode`, `blockFourierCoefficient_lowestVector_of_det_neg`, `blockFourierCoefficient_lowestVector_eps_iw` and `ψ'`. The sign `(-1)^k` in `ν⁻` cancels the sign in the coefficient.
6. If `det g > 0`, write `g = iw z · e^s · r(θ)` and transport step 4 with `hasSum_mul_posScalar` and `hasSum_mul_rot`. If `det g < 0`, then `det(εg) > 0` and `g = ε(εg) = ε iw z · e^s · r(θ)`, so step 5 is transported in the same way.
7. The bound: `‖ν^±(j)‖ ≤ ‖c^±(j)‖ ≤ max(K^±, 0) (1 + j)^{max(q⁺, q⁻)}`. Then `norm_extend_le` for `posMode` and `negMode` gives `‖μ(n)‖ ≤ (max(K⁺, 0) + max(K⁻, 0)) (1 + |n|)^{max(q⁺, q⁻)}`.
