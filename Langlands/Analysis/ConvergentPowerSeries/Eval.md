# Evaluation of convergent power series

`eval F z = ∑ d, a_d z^d` is the value of the series `F = ∑ a_d X^d` at `z : σ → ℂ`, defined as
a `tsum` (`monomialValue z d = z^d`). On a polydisc `polydisc r`, where `pnorm r F` is finite,
the series converges absolutely (`hasSum_eval`, `norm_eval_le`).

## Main results

- `eval_add`, `eval_sub`, `eval_mul`, `eval_neg`: on a polydisc where both series converge,
  evaluation is additive and multiplicative.
- `eval_C`, `eval_X`: constants and variables evaluate to themselves and to the coordinates.
- `eval_coe`: a polynomial, viewed as a power series, evaluates everywhere to its polynomial
  value.
