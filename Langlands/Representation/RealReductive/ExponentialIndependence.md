# Independence of exponentials on a real interval

`Langlands.sum_filter_eq_zero_of_eventually_exp_sum_eq_zero` groups a finite
complex exponential sum by frequency. If the sum vanishes at all sufficiently
small nonzero real times, the sum of coefficients at each frequency is zero.

The proof extends the sum to an entire function and applies the analytic
identity theorem at zero. It then uses Dedekind independence for the complex
characters of the additive group of `ℂ`. Differentiation at zero recovers the
frequency from its character, so the characters of distinct frequencies are
distinct. The argument combines Mathlib's
`AnalyticOnNhd.eq_of_frequently_eq` and `linearIndependent_monoidHom`.
