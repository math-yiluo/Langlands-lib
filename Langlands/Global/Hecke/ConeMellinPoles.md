# Poles of the dyadic Mellin continuation for a homogeneous weight

Module `Langlands.Global.Hecke.ConeMellinPoles`, namespace `Langlands.Global.Hecke`.

The module `Langlands.Global.Hecke.ConeMellin` continues Mellin transforms on a dyadic cone by
geometric sums of shell integrals: for theta data `T : D.ThetaData μ` the constant terms enter
through `T.Itilde w = (1 - (T.ratio w)⁻¹)⁻¹ * T.J w`, where `T.J w` is the integral of
`χ N^(w-1)` over the first shell `D.piece 0`. That formula has a possible simple pole at every
zero of `1 - (T.ratio w)⁻¹`, a whole vertical arithmetic progression of points. This module
shows that, when the weight `χ` is homogeneous of a fixed complex degree `e`, the germ of
`T.Itilde` is regular outside the single point `w₀ = -e / n` of this progression and has at
most a simple pole at `w₀`, with residue `T.J w₀ / (n log 2)`; the pole is genuine exactly when
`T.J w₀ ≠ 0`. It is an internal helper for locating the poles of completed Hecke
`L`-functions.

## Provenance

Internal. For a homogeneous weight the Mellin transform of the constant terms is classically
computed in polar coordinates (Tate's thesis, §4.4; Neukirch, *Algebraic Number Theory*, VII §8),
which shows directly that it has at most a single simple pole. The dyadic decomposition of
`Langlands.Global.Hecke.ConeMellin` replaces polar coordinates by shells, and this module
recovers the classical answer within that framework: the spurious zeros of the dyadic
denominator are cancelled by zeros of `T.J`, proved by rescaling the first shell. The argument
is not taken from the literature.

## Setting and notation

`D : DyadicCone E` with `n = finrank ℝ E`, `μ` an additive Haar measure on `E`, `T : D.ThetaData μ`,
and `e : ℂ`. The two hypotheses used are

- homogeneity of the weight: `hχ : ∀ x ∈ D.C, ∀ r : ℝ, 0 < r → T.χ (r • x) = exp (log r * e) * T.χ x`;
- the matching dyadic constant: `hl : T.l = exp (log 2 * e)`.

## Definitions

- `DyadicCone.shell a b = {x | x ∈ D.C ∧ a < D.N x ∧ D.N x ≤ b}`.

## Main results

Shells (for any `D`):

- `measurableSet_shell`, `smul_mem_C_iff` (`r • x ∈ C ↔ x ∈ C` for `r > 0`),
  `smul_mem_shell_iff` (`r • y` lies in the shell `(r^n a, r^n b]` iff `y` lies in `(a, b]`),
  `shell_union` (`(a, b] ∪ (b, c] = (a, c]` for `a ≤ b ≤ c`), `disjoint_shell`, `shell_subset`,
  `indicator_shell_smul`.
- `piece_zero_eq_shell`: `D.piece 0 = D.shell (2^n)⁻¹ 1`.
- `setIntegral_shell_smul` (change of variables, `μ` Haar): the integral of `h` over the shell
  `(r^n a, r^n b]` is `r^n` times the integral of `y ↦ h (r • y)` over `(a, b]`;
  `integrableOn_shell_smul_iff` is the corresponding statement for integrability.

Theta data with a homogeneous weight (namespace `DyadicCone.ThetaData`):

- `ratio_eq_exp` (assuming `hl`): `T.ratio w = exp (log 2 * (e + n w))`.
- `integrand_smul` (assuming `hχ`): for `x ∈ C` and `r > 0`,
  `χ (r • x) N(r • x)^(w-1) = exp (log r * (e + n w - n)) * (χ x N(x)^(w-1))`.
- `setIntegral_shell_scale` (assuming `hχ`): the integral of `χ N^(w-1)` over the shell
  `(r^n a, r^n b]` is `exp (log r * (e + n w))` times its integral over `(a, b]`.
- `J_eq_zero` (assuming `hχ`): if `exp (log 2 * (e + n w)) = 1` and `e + n w ≠ 0`, then
  `T.J w = 0`.
- `Itilde_eq` (assuming `hl`): `T.Itilde w = (1 - exp (-(log 2 * (e + n w))))⁻¹ * T.J w`.
- `hasDerivAt_den`, `differentiable_den`, `dslope_den_ne_zero`: for any `n : ℕ`, the function
  `w ↦ 1 - exp (-(log 2 * (e + n w)))` is entire with derivative
  `exp (-(log 2 * (e + n w))) * (log 2 * n)`; for `n > 0` its `dslope` at any of its zeros is
  nonzero there.
- `exists_analyticAt_eventuallyEq` (assuming `hχ`, `hl`): if `e + n w₀ ≠ 0`, there is `g`
  analytic at `w₀` with `T.Itilde = g` on a punctured neighbourhood of `w₀`
  (`T.Itilde =ᶠ[𝓝[≠] w₀] g`).
- `exists_analyticAt_sub_mul_eventuallyEq` (assuming `hl`): if `e + n w₀ = 0`, there is `g`
  analytic at `w₀` with `g w₀ = T.J w₀ / (log 2 * n)` and `(w - w₀) * T.Itilde w = g w` on a
  punctured neighbourhood of `w₀`.

So `T.Itilde` has at most one pole, at `w = -e / n`, at most simple, with residue
`T.J (-e/n) / (n log 2)`; it is a genuine pole exactly when `T.J (-e/n) ≠ 0`.

## Implemented proof

**Shells.** Homogeneity `N (r • x) = r^n N x` gives `smul_mem_shell_iff`, hence
`indicator_shell_smul`, and the Haar change of variables `Measure.integral_comp_smul`
(`∫ h (r • y) dμ = |r|^(-n) ∫ h dμ`) and `integrable_comp_smul_iff` give
`setIntegral_shell_smul` and `integrableOn_shell_smul_iff`. `piece_zero_eq_shell` unfolds
`level` with `Int.ceil_eq_iff` and compares logarithms.

**Scaling of the integrand.** `integrand_smul` rewrites `χ (r • x)` by `hχ`, `N (r • x)` by
`N_smul`, and both complex powers of positive reals as exponentials
(`ofReal_cpow_eq_exp`); the exponents add up after `log (r^n N x) = n log r + log (N x)`.
`setIntegral_shell_scale` combines this with `setIntegral_shell_smul`: the factor
`r^n exp (log r (e + n w - n))` equals `exp (log r (e + n w))`. `ratio_eq_exp` writes
`2 ^ (n w)` as `exp (n w log 2)` (`Complex.cpow_def_of_ne_zero`).

**Spurious zeros (`J_eq_zero`).** Let `z = e + n w`, so `exp (z log 2) = 1` and `z ≠ 0`, and
write `Φ = χ N^(w-1)` and `c = 2^(-n)`, so that `T.J w = ∫_{(c, 1]} Φ`. For `0 ≤ t ≤ n log 2` put
`r = exp (t / n)`, so `1 ≤ r^n ≤ 2^n`. Split `(c, 1] = (c, c r^n] ∪ (c r^n, 1]` and
`(c r^n, r^n] = (c r^n, 1] ∪ (1, r^n]`. By `setIntegral_shell_scale` with factor `2`, the integral
over `(1, r^n] = (2^n c, 2^n c r^n]` is `exp (z log 2)` times the integral over `(c, c r^n]`, that
is equal to it; and with factor `r`, the integral over `(c r^n, r^n]` is `exp (t z / n) T.J w`.
Hence `exp (t z / n) T.J w = T.J w` (integrability of each piece comes from integrability of
`Φ` on `piece 0`, through `integrableOn_shell_smul_iff` for `(1, r^n]`). Choosing
`t = min (n log 2) (π / a)` with `a = ‖z‖ / n` gives `0 < ‖t z / n‖ ≤ π`, so
`exp (t z / n) ≠ 1` (`Complex.exp_eq_one_iff`: a nonzero integer multiple of `2πi` has norm at
least `2π`), and therefore `T.J w = 0`.

**Germs.** By `Itilde_eq`, `T.Itilde = Dn⁻¹ T.J` with
`Dn w = 1 - exp (-(log 2 (e + n w)))`, entire with the derivative of `hasDerivAt_den`. If
`Dn w₀ ≠ 0`, `Dn⁻¹ T.J` is itself analytic at `w₀`. If `Dn w₀ = 0` and `e + n w₀ ≠ 0`, then
`T.J w₀ = 0` by `J_eq_zero`, and on `w ≠ w₀`
`T.Itilde w = dslope T.J w₀ w / dslope Dn w₀ w`; both `dslope`s are entire
(`Complex.differentiableOn_dslope`), and the denominator is nonzero at `w₀`
(`dslope_den_ne_zero`: its value is `Dn' w₀ = log 2 · n`). If `e + n w₀ = 0`, then `Dn w₀ = 0`
and `(w - w₀) T.Itilde w = T.J w / dslope Dn w₀ w` for `w ≠ w₀`, with value
`T.J w₀ / (log 2 · n)` at `w₀`. Analyticity uses `Differentiable.analyticAt`.
