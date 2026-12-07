# Left Fourier multipliers on `GL_2(ℝ)` and the top weight vector

Write `r(θ) = blockRotation 2 0 θ`, `ε = diag(-1, 1)` (`epsUnit`), `E₁₁ = diag(1, 0)`, `E₁₂` for the upper nilpotent matrix unit, and `R(X)` for the right derivative `rightDerivative`. For a function `f` on `GL_2(ℝ)` let

`f̂ₙ(g) = ∫₀^{2π} f(r(θ) g) e^{-inθ} dθ`

be its `n`-th left Fourier coefficient (`blockFourierCoefficient 2 0 n f g`).

An operator `T` on functions on `GL_2(ℝ)` is a *left Fourier multiplier with symbol* `λ : ℤ → ℂ` (`IsFourierMultiplier λ T`) if, on smooth functions `f`, it

- maps `f` to a smooth function,
- commutes with every right derivative: `R(X)(T f) = T(R(X) f)`, and
- satisfies `T f(g) = ∑ₙ λ(n) f̂ₙ(g) / 2π` for every `g`, the series converging unconditionally (`HasSum`).

The module compares two such operators on two explicit weight vectors. Fix `t ∈ ℂ` and `m ∈ ℕ`, put `k = m + 1` and `β(g) = g₂₂ - i g₂₁`, and use the weight vectors `w_{a,q,u,v}(g) = |det g|^a (det g)^q β(g)^u \overline{β(g)}^v` of the module `GLTwoWeightVectors`. Define, for `j, i ∈ ℤ` and `j' ∈ ℕ`,

- `P_j = w_{t - 3k/2 + 1, k, m - 1 - j, j}` (`hiP t m j`), of right weight `2j - m + 1`. For a complex character datum `d` with exponent `t` and `|weight d| = m`, `P_j` is the principal series vector `psVector d j` of the module `GLTwoPrincipalKFinite`.
- `Q_i = w_{t - k/2, k, -k - i, i}` (`lowQ t m i`), of right weight `k + 2i`. `Q_0` is the lowest weight vector `E = lowestVector t k` of the module `GLTwoLowestVector`.
- `Q'_{j'} = C(j', m) Q_{j' - m}` (`binQ t m j'`), of right weight `2j' - m + 1`, the same as `P_{j'}`. `Q'_m = E`.

The *lifted symbol* of `μ : ℤ → ℂ` is

`λ(n) = C(⌊(|n| + m - 1)/2⌋, m) μ(n)` (`liftMult m μ`), with `C(a, m) = 0` for `a < m`.

The main result `hiP_eq_lowestVector` says: if `T` is a left Fourier multiplier with symbol `liftMult m μ` and `T'` one with symbol `μ`, then `T P_m = T' E`. A distribution transform realizing the lowest weight vector `E` therefore realizes the top vector `P_m` of the principal series after the symbol is multiplied by the binomial factor. The proof does not follow a published argument: it is a direct computation with the explicit vectors above.

## Statements

Iterated derivatives along `E₁₂` (`iterE12 f n = R(E₁₂)ⁿ f`, module `GLTwoHolomorphicCoordinate`):

- `contMDiff_smul`, `contMDiff_iterE12`: scalar multiples and the iterated derivatives of a smooth function are smooth.
- `iterE12_add`, `iterE12_smul`, `iterE12_succ'`: `R(E₁₂)ⁿ` is additive and homogeneous on smooth functions, and `R(E₁₂)^{n+1} f = R(E₁₂)ⁿ (R(E₁₂) f)`.

A left Fourier multiplier `T` with symbol `λ` (namespace `IsFourierMultiplier`), on smooth functions:

- `map_add`, `map_smul`, `map_lin3`, `map_zero`: `T` is linear, and `T 0 = 0`.
- `iterE12_eq`, `iterE12_lin3`: `R(E₁₂)ⁿ (T f) = T(R(E₁₂)ⁿ f)`, and the value of `T(R(E₁₂)ⁿ ·)` at a point is linear on combinations of three smooth functions.
- `weightVector_one`: `T w_{a,q,u,v}(1) = λ(v - u)`.
- `weightVector_epsUnit`: `T w_{a,q,u,v}(ε) = (-1)^q λ(u - v)`.
- `weightVector_eq_zero`: for `u, v ∈ ℕ`, if `λ(n) = 0` for all `|n| ≤ u + v`, then `T w_{a,q,u,v} = 0`.
- `map_mul_right`: if `f(xy) = c f(x)` for all `x`, then `T f(gy) = c T f(g)`.
- `isHoloEigen`: if `2 R(E₁₁) f + 2i R(E₁₂) f = μ₀ f - h` with `h` smooth and `T h = 0`, then `T f` satisfies `2 R(E₁₁) T f + 2i R(E₁₂) T f = μ₀ T f` (`IsHoloEigen μ₀ (T f)`).
- `central`: if `R(1) f = c f`, then `R(1) T f = c T f`.

The two families:

- `psVector_eq_hiP`: `psVector d j = hiP (exponent d) |weight d| j`.
- `contMDiff_hiP`, `contMDiff_lowQ`, `contMDiff_binQ`: the vectors are smooth.
- `lowQ_zero`, `binQ_self`: `Q_0 = Q'_m = E`.
- `rightDerivative_e12_hiP`: `R(E₁₂) P_j = (2i)^{-1} ((m - 1 - j) P_{j+1} + (2j - m + 1) P_j - j P_{j-1})`.
- `rightDerivative_e12_lowQ`: `R(E₁₂) Q_i = (2i)^{-1} ((-m - 1 - i) Q_{i+1} + (2i + m + 1) Q_i - i Q_{i-1})`.
- `choose_mul_succ_cast`: `C(n, m)(n + 1) = C(n + 1, m)(n + 1 - m)` in `ℂ`.
- `rightDerivative_e12_binQ`: for `j ∈ ℕ`, `R(E₁₂) Q'_j = (2i)^{-1} ((m - 1 - j) Q'_{j+1} + (2j - m + 1) Q'_j - j Q'_{j-1})`, the same recursion as for `P_j`. (For `j = 0` the last term has coefficient `0`.)

The lifted symbol:

- `liftMult_mode`: if `|n| = |2j - m + 1|` with `j ∈ ℕ`, then `λ(n) = C(j, m) μ(n)`.
- `liftMult_eq_zero`: `λ(n) = 0` for `|n| ≤ m - 1`.

Comparison and uniqueness:

- `iterE12_hiP_binQ`: if `T` has symbol `liftMult m μ` and `T'` has symbol `μ`, then for `g₀ ∈ {1, ε}`, all `n ∈ ℕ` and all `j ∈ ℕ`, `T(R(E₁₂)ⁿ P_j)(g₀) = T'(R(E₁₂)ⁿ Q'_j)(g₀)`.
- `rightDerivative_mul_left_apply`, `iterE12_mul_left`: right derivatives commute with left translation, `R(X)(f(y ·))(g) = R(X) f(yg)`.
- `eq_zero_of_det_pos`: let `ψ` be smooth with `IsHoloEigen μ₀ ψ`, `R(1) ψ = c ψ`, and such that each right rotation of `ψ` is a multiple of `ψ`, pointwise in `g`. If `R(E₁₂)ⁿ ψ(1) = 0` for all `n`, then `ψ(g) = 0` whenever `det g > 0`.
- `eq_zero_of_iterE12`: under the same hypotheses, if moreover `R(E₁₂)ⁿ ψ(ε) = 0` for all `n`, then `ψ = 0`.
- `eq_of_iterE12`: two smooth functions with the same holomorphy eigenvalue, the same central derivative `R(1) ψᵢ = c ψᵢ` and the same right rotation factor `ψᵢ(g r(θ)) = κ(θ) ψᵢ(g)` are equal if their iterated `E₁₂`-derivatives agree at `1` and at `ε`.
- `hiP_eq_lowestVector`: `T P_m = T' E`.

## Proofs

Linearity of `T` on smooth functions follows from uniqueness of sums (`HasSum.unique`) and linearity of the left Fourier coefficients (`RealBlockJacquet.blockFourierCoefficient_add`, `_smul`). The commutation with `R(E₁₂)ⁿ` is induction on `n` with the derivative field of `IsFourierMultiplier`.

The values at `1` and `ε` come from the left Fourier coefficients computed in `GLTwoWeightVectors`: `(w_{a,q,u,v})̂ₙ(1)` is `2π` for `n = v - u` and `0` otherwise, and `(w_{a,q,u,v})̂ₙ(ε)` is `2π (-1)^q` for `n = u - v` and `0` otherwise. So the series for `T w(1)` and `T w(ε)` have a single nonzero term. `weightVector_eq_zero` uses that for `u, v ∈ ℕ` the left Fourier coefficients of `w_{a,q,u,v}` vanish for `|n| > u + v` (`blockFourierCoefficient_weightVector_eq_zero`). `map_mul_right` changes `g` to `gy` inside the integral defining `f̂ₙ`.

The recursions for `P_j` and `Q_i` are `rightDerivative_e12_weightVector` with the exponents rewritten. For `Q'_j = C(j, m) Q_{j-m}` the recursion for `Q_{j-m}` has coefficients `-(j + 1)`, `2j - m + 1`, `-(j - m)`. The identity `C(j, m)(j + 1) = C(j + 1, m)(j + 1 - m)` (Mathlib's `Nat.choose_mul_succ_eq`) turns `-(j + 1) C(j, m)` into `(m - 1 - j) C(j + 1, m)`, and the same identity at `j - 1` turns `(j - m) C(j, m)` into `j C(j - 1, m)`. For `j = 0` the product `C(0, m) m` vanishes. `liftMult_mode` evaluates `⌊(|n| + m - 1)/2⌋`: it is `j` if `2j + 1 ≥ m` and `m - 1 - j < m` otherwise, when also `j < m`, so both binomial coefficients vanish.

`iterE12_hiP_binQ` is induction on `n`. For `n = 0`, `weightVector_one` and `weightVector_epsUnit` give `T P_j(1) = λ(2j - m + 1)` and `T'(Q'_j)(1) = C(j, m) μ(2j - m + 1)`, and at `ε` the same with `n` replaced by `m - 1 - 2j` and the common factor `(-1)^k`. `liftMult_mode` identifies them. For the step, `R(E₁₂)^{n+1} = R(E₁₂)ⁿ R(E₁₂)`, the two recursions have the same coefficients, and `iterE12_lin3` reduces the claim at `j` to the claims at `j + 1`, `j`, `j - 1`. The last term is absent for `j = 0`.

`eq_zero_of_det_pos` writes `g = n(z) a(s) r(θ)` with `n(z) = iw z`, `Im z > 0`, and `a(s) = e^s · 1` (`exists_iwasawa`). The rotation and `central_ode` reduce `ψ(g)` to a multiple of `ψ(iw z)`, which vanishes by `eq_zero_of_iterE12_one` (the holomorphic coordinate argument of `GLTwoHolomorphicCoordinate`). For `det g < 0`, `eq_zero_of_iterE12` applies the positive case to the left translate `x ↦ ψ(εx)` at `εg`. That translate satisfies the same hypotheses, and its iterated `E₁₂`-derivatives at `1` are those of `ψ` at `ε`. `eq_of_iterE12` applies this to `ψ₁ - ψ₂`.

For `hiP_eq_lowestVector`, apply `eq_of_iterE12` to `ψ₁ = T P_m` and `ψ₂ = T' E`.

- Holomorphy: `holo_weightVector` gives `2 R(E₁₁) P_m + 2i R(E₁₂) P_m = (2t + k) P_m - 2m P_{m-1}`. For `m ≥ 1`, `P_{m-1} = w_{·,·,0,m-1}` and `liftMult_eq_zero` with `weightVector_eq_zero` give `T P_{m-1} = 0`, so `isHoloEigen` applies. For `E`, `isHoloEigen_lowestVector` gives eigenvalue `2t + k`.
- Central derivative: `R(1) P_m = 2t P_m` (`rightDerivative_one_weightVector`) and `R(1) E = 2t E` (`rightDerivative_one_lowestVector`), and `central` transfers this to `T P_m` and `T' E`.
- Rotation: both `P_m` and `E` have right weight `k`, and `map_mul_right` gives `ψᵢ(g r(θ)) = e^{ikθ} ψᵢ(g)`.
- Derivatives at `1` and `ε`: `R(E₁₂)ⁿ T P_m = T(R(E₁₂)ⁿ P_m)` and likewise for `T'`, and `E = Q'_m`, so `iterE12_hiP_binQ` with `j = m` applies.
