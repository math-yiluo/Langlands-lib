# Weight vectors on `GL_2(ℝ)`

For `g ∈ GL_2(ℝ)` put `β(g) = g₂₂ - i g₂₁` (`bottomEntry`, module `GLTwoLowestVector`). This is nonzero because the bottom row of an invertible matrix is nonzero. For `a ∈ ℂ`, `q ∈ ℕ` and `u, v ∈ ℤ` the module defines

`w_{a,q,u,v}(g) = |det g|^a (det g)^q β(g)^u \overline{β(g)}^v`

(`weightFormula` on all real `2 × 2` matrices, `weightVector` on `GL_2(ℝ)`). These functions are the usual explicit `SO(2)`-weight vectors of principal series of `GL_2(ℝ)`, written in a form adapted to the left action of the upper triangular Borel subgroup: `β` only depends on the bottom row, which the Borel subgroup scales by `x₁`. On `SO(2)`, `β^u \overline{β}^v` is the character `e^{i(v-u)θ}`. The module records the formulas for the left and right `SO(2)` actions, the right Lie algebra action and the principal series transformation law. All formulas are elementary and proved directly.

## Statements

Smoothness:

- `contDiffAt_weightFormula`, `contMDiff_weightVector`, `continuous_weightVector`: `w` is smooth on the open set of invertible matrices, hence smooth on `GL_2(ℝ)`.
- `lowestVector_eq_weightVector`: the vector `lowestVector t k` of `GLTwoLowestVector` is `w_{t - k/2, k, -k, 0}`.

Rotations, with `r(θ) = blockRotation 2 0 θ` and `ε = diag(-1, 1)` (`epsUnit`):

- `weightVector_mul_rot`: `w(g r(θ)) = e^{i(v-u)θ} w(g)`, so `w` has right weight `v - u`.
- `weightVector_one`, `weightVector_epsUnit`, `weightVector_rot`, `weightVector_rot_epsUnit`: `w(1) = 1`, `w(ε) = (-1)^q`, `w(r(θ)) = e^{i(v-u)θ}` and `w(r(θ) ε) = (-1)^q e^{i(u-v)θ}`.
- `blockFourierCoefficient_weightVector_one`, `blockFourierCoefficient_weightVector_epsUnit`: the left Fourier coefficient `∫₀^{2π} w(r(θ) g) e^{-inθ} dθ` (`blockFourierCoefficient 2 0 n`) at `g = 1` is `2π` if `n = v - u` and `0` otherwise. At `g = ε` it is `(-1)^q 2π` if `n = u - v` and `0` otherwise.
- `weightVector_rot_mul_mem_trigPoly`, `blockFourierCoefficient_weightVector_eq_zero`: for `u, v ≥ 0` the function `θ ↦ w(r(θ) g)` is a trigonometric polynomial of degree at most `u + v`. So all left Fourier coefficients of `w` with `|n| > u + v` vanish identically.

Right derivatives (`rightDerivative (matrixModel ℝ 2) X`, the derivative of `s ↦ w(g exp(sX))` at `0`), with `E₁₁`, `E₁₂` the matrix units:

- `rightDerivative_weightVector`: `R(X) w (g) = ((a + q) tr X + u β(gX)/β(g) + v \overline{β(gX)}/\overline{β(g)}) w(g)`. Here `β(gX)` is the same affine expression evaluated on the matrix `gX`.
- `weightVector_shift`, `weightVector_raise`, `weightVector_lower`: changing the exponents multiplies `w` by powers of `β` and `\overline{β}`. In particular `w_{u-1,v+1} = β^{-1} \overline{β} w_{u,v}` and `w_{u+1,v-1} = β \overline{β}^{-1} w_{u,v}`.
- `rightDerivative_e12_weightVector`: `R(E₁₂) w_{u,v} = (2i)^{-1} (u w_{u-1,v+1} + (v - u) w_{u,v} - v w_{u+1,v-1})`.
- `holo_weightVector`: `2 R(E₁₁) w_{u,v} + 2i R(E₁₂) w_{u,v} = (2(a + q) + 2v) w_{u,v} - 2v w_{u+1,v-1}`.
- `rightDerivative_one_weightVector`: `R(1) w = (2(a + q) + u + v) w`.

Principal series:

- `weightVector_diag_mul`: for `x = diag(x₀, x₁)` and upper unipotent `n`, `w(x n g) = |x₀|^a x₀^q · |x₁|^a x₁^q x₁^{u+v} · w(g)`.
- `weightVector_mem_principalSeries`: let `d` be a complex character datum with exponent `t`, `m = |weight d|` and `k = m + 1`. If `u + v = m - 1`, then `w_{t - 3k/2 + 1, k, u, v}` lies in `principalSeries ℝ 2` of the ordered pair of characters `cLow d = sgn^k |·|^{t - m/2}` and `cHigh d = |·|^{t + m/2}` (module `RealTemperedFormProof`). The principal series is normalized by `δ_B^{1/2}`, which contributes `|x₀|^{1/2} |x₁|^{-1/2}`.

## Proofs

Smoothness: `|det|^a` is smooth where `det ≠ 0` (`PrincipalSeriesExtension.contDiffAt_ofReal_cpow`). `det^q` is a polynomial. Integer powers of the nonvanishing smooth functions `β` and `\overline{β}` are smooth (`contDiffAt_zpow_comp`, via `pow` and `inv`). The function on `GL_2(ℝ)` is the restriction of this formula (`contMDiff_of_contDiffOn`).

Rotations: `det r(θ) = 1`, `β(g r(θ)) = e^{-iθ} β(g)` (`bottomEntry_mul_rot`) and its conjugate `\overline{β}(g r(θ)) = e^{iθ} \overline{β}(g)` (`conj_bottomEntry_mul_rot`). Raising to the powers `u`, `v` gives the weight. The values at `r(θ) ε` use `r(θ) ε = ε r(-θ)` (`rot_mul_epsUnit`). The left Fourier coefficients at `1` and `ε` are coefficients of a single exponential (`coeff_expMode`, module `RealBlockFourierFinite`). For `u, v ≥ 0`, `β(r(θ) g)` and its conjugate are combinations of `cos θ` and `sin θ` (`bottomEntry_rot_mul`, `affine_mem_trigPoly`). Their powers and products stay in the trigonometric polynomials of the added degrees (`pow_mem_trigPoly`, `mul_mem_trigPoly`), whose higher coefficients vanish (`coeff_eq_zero_of_mem_trigPoly`).

Right derivatives: `R(X) w (g)` is the Fréchet derivative of the formula at `g` in the direction `gX` (`rightDerivative_eq_fderiv`, `rightDerivative_weightVector_eq_fderiv`). It is computed along the line `s ↦ g + s gX`. On this line `det = det g · (1 + s tr X + s² det X)` (`det_line`) and `β = β(g) + s β(gX)` (`bottomEntry_line`). For small `s` the factor `1 + s tr X + s² det X` is positive, so `|det|^a` splits as `|det g|^a (1 + s tr X + s² det X)^a`. The restricted function is then a one-variable complex model whose derivative at `0` is computed by `hasDerivAt_weightModel` (product, power, complex power and integer power rules). The real derivative is read off by `HasDerivAt.comp_ofReal`. For `E₁₁`, `E₁₂` one has `tr E₁₁ = 1`, `tr E₁₂ = 0`, `β(g E₁₁) = -i g₂₁` and `β(g E₁₂) = g₂₁`. Substituting `g₂₁ = (\overline{β} - β)/(2i)` (`conj_bottomEntry_sub`) and the raising and lowering identities gives the tridiagonal formula and the Cauchy-Riemann formula by field arithmetic. For `X = 1`, `β(g) = β(g · 1)` and `tr 1 = 2`.

Principal series: for `y = x n g` one has `det y = x₀ x₁ det g` and the bottom row of `y` is `x₁` times that of `g`. So `β(y) = x₁ β(g)` (`weightVector_diag_mul`). For `weightVector_mem_principalSeries` the first factor is rewritten as `|x₀|^{a} x₀^{k} = (x₀/|x₀|)^k |x₀|^{a + k}` (`abs_cpow_mul_pow`). The sign power is reduced modulo `2` (`sign_pow_mod_two`). The second factor is `x₁^{k + u + v} = x₁^{2m} = |x₁|^{2m}`. The remaining identity is a comparison of the exponents of `|x₀|` and `|x₁|` (`Complex.cpow_add`).
