# Mellin continuation from the scalar Poisson identity

Fix a real rate `λ` (`rate` in Lean) and functions `W, V : ℝ → ℂ` of the
real scalar logarithm `t`. The weight `mellinWeight λ s t` is
`exp (λ s t)`, of absolute value `exp (λ Re(s) t)` (`norm_mellinWeight`).
`positiveMellin λ W s` is the integral of `W(t) exp(λ s t)` over `t > 0`.

`HasPositiveExponentialMoments λ W` says that `‖W(t)‖ exp(σ λ t)` is
integrable on `t > 0` for every real `σ`. By
`positiveExponentialMoments_of_decay`, a measurable `W` has this property
whenever, for every `r` above some fixed bound, `‖W(t)‖ ≤ K exp(-r t)` for
all `t` with some constant `K ≥ 0`. For a measurable `W` with all positive
exponential moments, the parameter-integral theorem
`UnequalAnalytic.differentiable_integral_mul_cexp` makes `positiveMellin λ W`
entire (`differentiable_positiveMellin`).

For complex constants `a, b` and a real `n`, `continuedMellin` is

$$
L_W(s) + L_V(n-s) + \frac{b}{\lambda(s-n)} - \frac{a}{\lambda s},
$$

where `L_W` and `L_V` are the positive Mellin integrals. When `W` and `V`
are measurable with all positive exponential moments, it is meromorphic on
`ℂ` (`meromorphic_continuedMellin`). If moreover `λ > 0` and `n ≥ 0`, it is
analytic on the half-plane `Re(s) > n` (`analyticOnNhd_continuedMellin`).

`continuedMellin_eq_integral` assumes `λ > 0`, `n ≥ 0`, that `V` is
measurable with all positive exponential moments, and the Poisson identity

$$
W(t) + a = e^{-\lambda n t}\,\bigl(V(-t) + b\bigr) \qquad (t \in ℝ).
$$

For `Re(s) > n` with `W(t) exp(λ s t)` integrable on `ℝ`, it shows that
`continuedMellin` equals the full Mellin integral of `W`. The proof splits
the integral at zero. On `t ≤ 0` the Poisson identity rewrites the integrand
as the reflected integrand of `V` at `n - s`, plus `b exp(λ(s-n)t)`, minus
`a exp(λ s t)`. The reflected part integrates to `L_V(n-s)` by the change of
variables `t ↦ -t`. The two exponentials integrate over `t ≤ 0` to
`b/(λ(s-n))` and `a/(λ s)`, since `λ(s-n)` and `λ s` have positive real
part.

`swap_poissonRelation` shows that the same identity, evaluated at `-t` and
multiplied by `exp(-λ n t)`, gives `V(t) + b = e^{-λ n t} (W(-t) + a)`. So
the hypotheses hold with `W, a` and `V, b` exchanged. Finally,
`continuedMellin_reflection` shows the identity

$$
\operatorname{continuedMellin}_{W,V,a,b}(s)
  = \operatorname{continuedMellin}_{V,W,b,a}(n-s)
$$

for every complex `s`. It is an algebraic rearrangement that also holds at
`s = 0` and `s = n`, where Lean assigns the value zero to a division by zero.

The calculation is the logarithmic form of the split Mellin computation
in A. Weil, *Basic Number Theory*, 2nd ed. (1973), Chapter XI §2,
Proposition 2 and proof, printed pp. 203–206 (PDF pp. 220–223). The retained
source is `weil-1973-basic-number-theory`, SHA-256
`32fff78f8ccc5d6378907941e26746c34e20fc3adf5096508844cfe8a301e33b`.
