# Convergence and holomorphy of the skew-line integral

This module proves `Langlands.Endoscopy.SU21.TraceConvergenceStatement`, stated in
`Langlands/Endoscopy/SU21/TraceIntegral.lean`, as the theorem
`Langlands.Endoscopy.SU21.traceConvergenceStatement`.

Let `E/F` be a separable quadratic extension of non-archimedean local fields of
characteristic zero, let `E₀ = TraceZero F E` be the skew line of trace-zero
elements, and let `dy` be any additive Haar measure on `E₀`. For a unitary
character `χ` of `Eˣ` and `s ∈ ℂ` with `Re s < 1/2`, the theorem gives

* integrability of `y ↦ χ(1 + y) |1 + y|_E^{s - 1}` (`lineIntegrand χ s`) for
  `dy`, and
* complex analyticity of `s ↦ A(s, χ) = ∫ χ(1 + y) |1 + y|_E^{s - 1} dy`
  (`lineIntegral dy χ`) at `s`.

Here `|·|_E` is `LocalField.residueNormalizedAbsoluteValue E`. This is the
convergence assertion at the beginning of the proof of Lemma 2.7.2 in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, printed pp. 56–57
(registered PDF `agikms-2410-13504-v3-pdf`). The source asserts it with the
reason that `|1 + y|_E` behaves like `|y|_E = |x|_F^2` for large `y = x δ`; the
proof below makes that comparison precise and adds the analyticity argument.

## Comparison of absolute values

`residueNormalizedAbsoluteValue_algebraMap` proves, for a finite extension `E/F`
of non-archimedean local fields and `x ∈ F`,

`|x|_E = |x|_F ^ [E : F]`.

For `x ≠ 0`, multiplication by `x` on `E` scales an additive Haar measure of `E`
by the modulus of `x` as an element of `Eˣ` (`map_mul_left_addHaar`, applied
with `E` as a local field), and also by the modulus of the norm
`N_{E/F}(x) = x^[E:F]` as an element of `Fˣ` (`map_mul_left_addHaar_algebra`
from `Langlands.HarmonicAnalysis.LinearHaarScaling`, applied with `E` as a
finite-dimensional `F`-vector space). Evaluating both on a compact neighbourhood
of `0`, which has positive finite measure, identifies the two moduli.
`HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue`
identifies each modulus with the residue-normalized absolute value.

`residueNormalizedAbsoluteValue_one_add` proves the ultrametric fact
`|1 + w| = |w|` when `|w| > 1`.

## A scalar coordinate on the skew line

`exists_traceZero_ne_zero` gives `δ ∈ E₀` with `δ ≠ 0`: `E₀` is the kernel of the
trace `E → F`, and a linear map from a space of dimension 2 to one of
dimension 1 has nonzero kernel.

For such `δ`, `lineEquiv hδ : F ≃ₜ+ TraceZero F E` is the map `x ↦ x δ`
(`lineMap δ`) as an isomorphism of topological additive groups. Its inverse is
`lineCoord δ y = Tr_{E/F}(y δ⁻¹) / 2`; the identity
`lineMap δ (lineCoord δ y) = y` uses that `y δ⁻¹` is fixed by the Galois
conjugation when `y, δ ∈ E₀` (`bar_traceZero`), so it equals half its trace. The
inverse is continuous because `F`-linear maps out of `E` are continuous for the
module topology.

## The integral over `F`

`integrable_one_add_mul_rpow` proves: if `[E : F] = 2`, `d ∈ E` is nonzero,
`1 + x d ≠ 0` for all `x ∈ F`, `τ < 1/2` and `ν` is an additive Haar measure on
`F`, then

`x ↦ exp((τ - 1) log |1 + x d|_E) = |1 + x d|_E^{τ - 1}`

is `ν`-integrable. The function `k` is continuous, so it is integrable on every
compact set. Let `r = |ϖ|_F < 1` for a uniformizer `ϖ` (`r = q⁻¹` with `q` the
residue cardinality), `L = log r < 0`, `a = |d|_E` and `R = max 1 a⁻¹`. Put

* `D n = {x : |x|_F ≤ R / r^n}` (compact closed balls), and
* `S n = {x : R / r^n < |x|_F ≤ R / r^(n+1)}` (shells), so `S n ⊆ D (n+1)`.

Then `F = D 0 ∪ ⋃ₙ S n`, since `|x|_F ≤ R / r^n` for large `n`.

* Haar measure of the balls: `D n` is the preimage of `D 0` under
  multiplication by `ϖ^n`, so `ν(D n) = r^{-n} ν(D 0)` by
  `map_mul_left_addHaar` and the identification of the modulus with `|·|_F`.
* The integrand on a shell: for `x ∈ S n`, `|x d|_E = |x|_F^2 a` by the
  comparison above with `[E : F] = 2`. Since `|x|_F > R / r^n` and
  `R^2 a ≥ 1`, this value exceeds `r^{-2n} ≥ 1`. Hence `|1 + x d|_E = |x|_F^2 a`, and so
  `log |1 + x d|_E ≥ log r^{-2n} = -2nL`. Since `τ - 1 < 0`, this gives
  `k x ≤ exp(2n(1 - τ)L)`.
* The integral over a shell: therefore
  `∫_{S n} |k| dν ≤ exp(2n(1 - τ)L) · r^{-(n+1)} ν(D 0) = ν(D 0) r⁻¹ ρ^n`
  with `ρ = exp((1 - 2τ)L) < 1`, because `1 - 2τ > 0` and `L < 0`.

The shell integrals are thus dominated by a convergent geometric series, so
`integrableOn_iUnion_of_summable_integral_norm` gives integrability of `k` on
`⋃ₙ S n`. Together with integrability on the compact ball `D 0`, `k` is
integrable on `F`.

## Integrability on the skew line

`lineLog y = log |1 + y|_E` is continuous on `E₀`, since `1 + y` is a unit
(`shiftUnit y`) and the absolute value is continuous
(`Plancherel.continuous_residueNormalizedAbsoluteValue`); this is
`continuous_lineLog`. The theorem `continuous_shiftUnit` proves that
`y ↦ 1 + y ∈ Eˣ` is continuous.

`integrable_exp_lineLog` proves that `y ↦ exp((τ - 1) lineLog y)` is integrable
for any additive Haar measure `dy` on `E₀` when `τ < 1/2`. The pushforward `ν` of
`dy` along the inverse of `lineEquiv hδ` is an additive Haar measure on `F`
(`ContinuousAddEquiv.isAddHaarMeasure_map`), and `dy` is the pushforward of `ν`
along `lineEquiv hδ`. Integrability against `dy` is therefore integrability of
`x ↦ exp((τ - 1) log |1 + x δ|_E)` against `ν` (`integrable_map_equiv`), which
is `integrable_one_add_mul_rpow` with `d = δ`.

## The theorem

`traceConvergenceStatement` proves the statement as follows.

* Integrability. Since `χ` is unitary,
  `‖lineIntegrand χ s y‖ = exp((Re s - 1) lineLog y)`. The integrand is
  continuous, hence measurable, and integrability follows from
  `integrable_exp_lineLog` with `τ = Re s` by domination (`Integrable.mono'`).
* Analyticity. Put `f y = χ(1 + y) exp(-lineLog y)` and `ℓ y = -lineLog y`. Then
  `A(s, χ) = G(-s)` with `G(u) = ∫ f y · exp(u ℓ y) dy`. For every real
  `t > -1/2`, `‖f y‖ exp(t ℓ y) = exp((-t - 1) lineLog y)` is integrable, by
  `integrable_exp_lineLog` with `τ = -t < 1/2`. The Library lemma
  `Langlands.Global.RankinSelbergGlobal.RealConvergenceAnalysis.differentiableOn_integral_cexp_mul`
  then shows that `G` is complex differentiable on the half-plane
  `{u : Re u > -1/2}`. Composing with negation, `s ↦ A(s, χ)` is complex
  differentiable on the open half-plane `{s : Re s < 1/2}`, hence analytic at
  each of its points (`DifferentiableOn.analyticAt`).

The universes of `F` and `E` are those of the statement, and `dy` is an arbitrary
`AdditiveHaarMeasure (TraceZero F E)`.
