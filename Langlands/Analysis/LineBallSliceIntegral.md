# Integrals over regions sliced into segments, and the slices of a ball by lines

The module `Langlands.Analysis.LineBallSliceIntegral` works in the namespace
`Langlands.Analysis` and imports only Mathlib. It writes the integral over a region of
`X × ℝ` whose slices are segments as an iterated integral with interval integrals inside, and it
computes the segment cut out of a line `t ↦ v + t e` by a closed ball of radius `R` in a real
inner product space.

## Definitions

Let `E` be a real inner product space, `v, e ∈ E` and `R ∈ ℝ`.

- `lineBallDiscriminant v e R` is `Δ = ⟪e, v⟫² − ‖e‖² (‖v‖² − R²)`. Writing the unscaled
  quadratic polynomial `‖v + t e‖² − R²` in the real variable `t` as `a t² + 2 b t + c`, with
  `a = ‖e‖²`, `b = ⟪e, v⟫` and `c = ‖v‖² − R²`, it is the reduced discriminant `b² − a c`; the
  ordinary discriminant of that polynomial is `4 Δ`. Completing the square
  gives `‖e‖² (‖v + t e‖² − R²) = (‖e‖² t + ⟪e, v⟫)² − Δ` for all `v`, `e`, `R`, `t`. Only when
  `e ≠ 0` and `R ≥ 0` does this make `‖v + t e‖ ≤ R` equivalent to `(‖e‖² t + ⟪e, v⟫)² ≤ Δ`
  (see the results below).
- `lineBallLow v e R` is `(−⟪e, v⟫ − √Δ) / ‖e‖²` and `lineBallHigh v e R` is
  `(−⟪e, v⟫ + √Δ) / ‖e‖²`, where `√` is Mathlib's `Real.sqrt`, which is `0` on negative
  numbers. They are the endpoints used to integrate over the parameters `t` with
  `‖v + t e‖ ≤ R`. For `e ≠ 0` and `R ≥ 0` these parameters form the closed interval between
  them when `Δ ≥ 0` (a single point when `Δ = 0`) and the empty set when `Δ < 0`, in which case
  the two values coincide; in all cases they agree almost everywhere with the half-open
  interval between the two values.

## Results

- `lineBallLow_le_lineBallHigh`: `lineBallLow v e R ≤ lineBallHigh v e R`, for all `v`, `e`
  and `R`.
- `sq_mul_norm_add_smul_sq_sub`: completing the square,
  `‖e‖² (‖v + t e‖² − R²) = (‖e‖² t + ⟪e, v⟫)² − lineBallDiscriminant v e R` for all real
  `t`.
- `norm_add_smul_le_iff`: if `e ≠ 0` and `R ≥ 0`, then
  `‖v + t e‖ ≤ R ↔ (‖e‖² t + ⟪e, v⟫)² ≤ lineBallDiscriminant v e R`.
- `lineBall_subset_Icc`: if `e ≠ 0` and `R ≥ 0`, every `t` with `‖v + t e‖ ≤ R` lies in the
  closed interval `[lineBallLow v e R, lineBallHigh v e R]`.
- `Ioo_subset_lineBall`: if `e ≠ 0` and `R ≥ 0`, every `t` in the open interval
  `(lineBallLow v e R, lineBallHigh v e R)` satisfies `‖v + t e‖ ≤ R`.
- `lineBall_eq_Icc`: if `e ≠ 0`, `R ≥ 0` and `lineBallDiscriminant v e R ≥ 0`, then
  `{t | ‖v + t e‖ ≤ R} = [lineBallLow v e R, lineBallHigh v e R]`.
- `lineBall_eq_empty`: if `e ≠ 0`, `R ≥ 0` and `lineBallDiscriminant v e R < 0`, then
  `{t | ‖v + t e‖ ≤ R}` is empty.
- `lineBall_ae_eq_Ioc`: if `e ≠ 0` and `R ≥ 0`, the set `{t | ‖v + t e‖ ≤ R}` equals the
  half-open interval `(lineBallLow v e R, lineBallHigh v e R]` up to a Lebesgue null set. This
  covers the degenerate cases: for `Δ < 0` both sets are empty, and for `Δ = 0` the set is a
  single point while the half-open interval is empty.
- `setIntegral_eq_integral_intervalIntegral`. Let `(X, μ)` be a measure space with `μ`
  s-finite, `F` a real normed space, `f : X × ℝ → F`,
  `D ⊆ X × ℝ` measurable and `lo, hi : X → ℝ`. Suppose that for `μ`-almost every `x`,
  `lo x ≤ hi x` and the slice `{t | (x, t) ∈ D}` equals `(lo x, hi x]` up to a Lebesgue null
  set. If `f` is integrable on `D` for `μ × Lebesgue`, then `x ↦ ∫_{lo x}^{hi x} f(x, t) dt` is
  `μ`-integrable and

  `∫_D f d(μ × Lebesgue) = ∫_X (∫_{lo x}^{hi x} f(x, t) dt) dμ(x)`.

  The inner integrals are Mathlib interval integrals `∫ t in lo x..hi x, f (x, t)`. As
  everywhere in Mathlib, the Bochner integrals are defined to be `0` when `F` is not complete,
  so the identity is meaningful for Banach spaces `F`.
- `setIntegral_lineBall_eq_integral_intervalIntegral`: the case
  `D = {(x, t) | ‖v x + t e‖ ≤ R}` for a map `v : X → E`, a nonzero direction `e` and `R ≥ 0`,
  with `lo x = lineBallLow (v x) e R` and `hi x = lineBallHigh (v x) e R`. As above, `μ` is
  s-finite, and the measurability of `D` and the integrability of `f` on `D` for
  `μ × Lebesgue` are hypotheses; the conclusions are the integrability in `x` of the interval
  integrals and the integral identity.

## Proof

Expanding `‖v + t e‖² = ‖v‖² + 2t⟪e, v⟫ + t²‖e‖²` and multiplying by `‖e‖²` gives the completed
square. For `e ≠ 0` the factor `‖e‖²` is positive and, as `R ≥ 0` and norms are nonnegative,
`‖v + t e‖ ≤ R` is equivalent to `‖v + t e‖² ≤ R²`; this gives `norm_add_smul_le_iff`. From
`(‖e‖² t + ⟪e, v⟫)² ≤ Δ` one gets `|‖e‖² t + ⟪e, v⟫| ≤ √Δ`, hence `t` lies between the two
ends. Conversely, a `t` strictly between the ends forces `√Δ > 0`, so `Δ ≥ 0` and
`(‖e‖² t + ⟪e, v⟫)² < (√Δ)² = Δ`. The set `{t | ‖v + t e‖ ≤ R}` is therefore contained in the
closed interval and contains the open one; it differs from `(lineBallLow, lineBallHigh]` at most
in the two end points, a null set. If `Δ ≥ 0`, every `t` of the closed interval satisfies
`−√Δ ≤ ‖e‖² t + ⟪e, v⟫ ≤ √Δ`, hence `(‖e‖² t + ⟪e, v⟫)² ≤ (√Δ)² = Δ`, which gives
`lineBall_eq_Icc`. If `Δ < 0`, the inequality `(‖e‖² t + ⟪e, v⟫)² ≤ Δ` has no solution, which
gives `lineBall_eq_empty`.

For the iterated integral, the function `D.indicator f`, equal to `f` on `D` and to `0`
elsewhere, is integrable on `X × ℝ`, and
Fubini's theorem (`MeasureTheory.integral_prod` together with
`MeasureTheory.Integrable.integral_prod_left`) integrates out `t` first. For almost every `x`
the inner integral of the indicator function is the integral of `f(x, ·)` over the slice, which
by the hypothesis on the slice equals the integral over `(lo x, hi x]`, that is the interval
integral from `lo x` to `hi x` since `lo x ≤ hi x`. The ball case combines this with
`lineBallLow_le_lineBallHigh` and `lineBall_ae_eq_Ioc`, which hold for every `x`.

## Origin

The module is internal, elementary measure theory, written for the truncated integrals of
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §II.2, printed
pp. 646–647 (PDF pp. 43–44; `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`). For a large real `T` they
write `∫_D^T` for the integral over `D ∩ {s : ‖Im s‖ ≤ 2T}`, where `D` is a set of complex
parameters `s` and `‖·‖` is the usual Euclidean norm of the real vector `Im s`. To move such an
integral along a real direction `e`, one writes the imaginary part of a point of the domain as
`v(x) + t e`, with `t` the imaginary part of the coordinate along `e` and `x` the remaining
parameters. The condition `‖v(x) + t e‖ ≤ 2T` of this module, with `R = 2T`, is the condition
`‖Im s‖ ≤ 2T` pulled back to these coordinates. It describes the whole truncated region when
the domain is parametrized by full real `t`-lines with the indicated product measure, as for
MW's integrals over the affine sets `{s ∈ V(p) : Re s = λ}`; for a general `D` the slices are
further cut by the condition that the point with coordinates `(x, t)` lies in `D`, which this
module does not treat. For fixed `x` the slice of the ball condition agrees Lebesgue almost everywhere with the half-open
interval between `lineBallLow` and `lineBallHigh`; the slice is empty or a single point for the
`x` whose line misses the ball or touches it. Here `E` is any real inner product space in which
the imaginary parts are taken. The vectors `v(x)` need not be orthogonal to `e`, which is why
the intervals are not centred at `t = 0`. The theorem `setIntegral_eq_integral_intervalIntegral`
also gives the integrability, in the remaining parameters, of the inner interval integrals.
