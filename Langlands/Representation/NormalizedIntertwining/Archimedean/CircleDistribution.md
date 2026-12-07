# Distributions on the rotations of `O(2)` from Fourier coefficients

This module writes a Fourier multiplier on the rotation circle of `O(2)` as a finite sum of finite measures applied to derivatives. Given `μ : ℤ → ℂ` with `‖μ n‖ ≤ C (1 + |n|)^p`, it builds the data `(D, c, ν)` of `distributionTransform` (module `PrincipalSeriesDistributionQuotient`) for `GL_2(ℝ)` such that, for every smooth `f` and every `g`,

`distributionTransform ℝ D c ν f g = ∑ₙ μₙ Φₙ(f)(g) / (2π)`,

where `Φₙ(f)(g) = blockFourierCoefficient 2 0 n f g = ∫₀^{2π} f(r(θ) g) e^{-inθ} dθ` and `r(θ) = blockRotation 2 0 θ`. This is the standard fact that a distribution on the circle with polynomially bounded Fourier coefficients is a finite-order derivative of a continuous function. It is the case of `SO(2)` in the realization of `(𝔤, K)`-maps by distributions on `K`.

## Notation

`rot θ = r(θ)` and `rotGen = W = rotationGenerator 2 0`, the skew matrix with `r(θ) = exp(θ W)`. `rotK θ` is `r(θ)` as an element of `unitaryCompact ℝ 2`. `rotGen_conjTranspose` records `Wᵀ = -W`. `rot_add` and `rot_two_pi` restate the Library's `RealBlockRotation.blockRotation_add` and `blockRotation_two_pi` for `N = 2`, `p = 0`.

## Derivatives along the rotation

- `contMDiff_iteratedRightDerivative`: iterated right derivatives of smooth functions are smooth.
- `hasDerivAt_rot_comp`: the derivative of `t ↦ h(r(t))` at `θ` is the right derivative `R(W)h(r(θ))`. It follows from `hasDerivAt_mul_matrixExpUnit_smul` and `r(θ + s) = r(θ) exp(sW)`.
- `iteratedRightDerivative_replicate_rot`: `R(W)^q h(r(θ))` is the `q`-th derivative of `t ↦ h(r(t))` at `θ`, by induction on `q`. Consequently these derivatives are continuous (`continuous_iteratedDeriv_rot`) and `2π`-periodic (`iteratedDeriv_rot_periodic`).

## Fourier coefficients of derivatives

`coeff k v = ∫₀^{2π} v(θ) e^{-ikθ} dθ` is the Library's `RealBlockFourierFinite.coeff`.

- `coeff_deriv`: for a `C¹` function `v` with `v(2π) = v(0)`, `coeff k v' = ik · coeff k v`. The proof integrates by parts (`intervalIntegral.integral_mul_deriv_eq_deriv_mul`); the boundary term cancels because `e^{-2πik} = 1` (`expNeg_two_pi`).
- `coeff_iteratedDeriv_rot`: `coeff k (dᵠ/dtᵠ h(r(t))) = (ik)^q coeff k (h ∘ r)`, by induction on `q`.

## Pairing with an absolutely convergent Fourier series

For `κ : ℤ → ℂ` with `∑ ‖κₙ‖ < ∞`, `density κ θ = ∑ₙ κₙ e^{inθ}` is continuous (`continuous_density`).

- `hasSum_integral_mul_density`: for continuous `v`, `∫₀^{2π} v K = ∑ₙ κₙ coeff_{-n}(v)`. The series of continuous functions `v(θ) κₙ e^{inθ}` converges in sup norm on `[0, 2π]`, so it may be integrated term by term (`intervalIntegral.hasSum_intervalIntegral_of_summable_norm`).
- `hasSum_pairing`: for smooth `h` and `M ∈ ℕ`,

  `∑_{j=0}^{M} C(M, j) (-1)^j ∫₀^{2π} R(W)^{2j} h(r(θ)) K(θ) dθ = ∑ₙ κₙ (1 + n²)^M coeff_{-n}(h ∘ r)`.

  Each `j`-term is `hasSum_integral_mul_density` applied to the `2j`-th derivative together with `coeff_iteratedDeriv_rot`; since `(-in)^{2j} (-1)^j = n^{2j}`, the binomial theorem (`add_pow`) sums the factors to `(1 + n²)^M`.

## Measures on the rotations

Let `O(2) = unitaryCompact ℝ 2` carry a measurable structure that is its Borel structure. For a real function `w`, `rotMeasure w` is the image under `θ ↦ r(θ)` of the measure `max(w(θ), 0) dθ` on `(0, 2π]`.

- `isFiniteMeasure_rotMeasure`: it is finite when `w` is continuous.
- `integral_rotMeasure`: for continuous `w` and continuous `Φ` on `O(2)`, `∫ Φ d(rotMeasure w) = ∫₀^{2π} Φ(r(θ)) max(w(θ), 0) dθ`.

A complex continuous `K` is recombined from four nonnegative weights: `partWeight K` lists `Re K, -Re K, Im K, -Im K`, and `partSign = (1, -1, i, -i)`. `sum_partSign_mul` states `∑ᵢ partSign i · max(partWeight K i θ, 0) = K(θ)`, from `max(a, 0) - max(-a, 0) = a`.

## The main statement

`summable_norm_coefficientDensity`: if `‖μₙ‖ ≤ C (1 + |n|)^p`, then `κₙ = μ_{-n} / ((1 + n²)^{p+1} · 2π)` is absolutely summable. For `n ≠ 0` one has `1 + |n| ≤ 1 + n²` and so `‖κₙ‖ ≤ (C / 2π) / n²`; the comparison uses `Real.summable_one_div_int_pow`.

`exists_circleDistribution`: for `μ` as above, with the Borel structure on `O(2)`, there are `r`, words `D_j` in the Lie algebra of `O(2)`, coefficients `c_j` and finite measures `ν_j` on `O(2)` such that every `X` in each `D_j` satisfies `Xᵀ = -X`, and for every smooth `f` on `GL_2(ℝ)` and every `g`, the series `∑ₙ μₙ Φₙ(f)(g) / (2π)` converges to `distributionTransform ℝ D c ν f g`.

Proof. Put `M = p + 1`, take `κ` as above and `K = density κ`. The index set is `Fin 4 × Fin (M + 1)`, identified with `Fin (4(M + 1))` by `finProdFinEquiv`. For the index `(i, j)`, `D = W^{2j}` (the list of `2j` copies of `W`), `c = partSign i · C(M, j) (-1)^j` and `ν = rotMeasure (partWeight K i)`. Put `h = R(g) f`, which is smooth. By `integral_rotMeasure` and `sum_partSign_mul`, `distributionTransform ℝ D c ν f g` equals the left side of `hasSum_pairing` for `h`. Since `h(r(θ)) = f(r(θ) g)`, `coeff_{-n}(h ∘ r) = Φ_{-n}(f)(g)` (`blockFourierCoefficient_eq_coeff`), and `κₙ (1 + n²)^M = μ_{-n} / (2π)`. Reindexing by `n ↦ -n` gives the stated series.
