# Continuous characters of `ℝ` and of the positive reals

Lean module: `Langlands.Analysis.ContinuousExponentialCharacter`.

## Character formulas

* `Langlands.ContinuousCharacterReal.exists_eq_exp`: if `f : ℝ → ℂ` is continuous, `f 0 = 1` and
  `f (x + y) = f x * f y` for all `x y`, then there is `c : ℂ` with `f x = exp (c * x)` for all
  `x`.
* `exists_eq_cpow_of_continuous`: if `χ : ℝ → ℂ` is continuous on `(0, ∞)`, `χ 1 = 1` and
  `χ (r * t) = χ r * χ t` for `r, t > 0`, then there is `s : ℂ` with `χ r = (r : ℂ) ^ s` for all
  `r > 0` (complex power, `Complex.cpow`).

## Proof

The additive formula comes from `Langlands.Analysis.ContinuousCharacterReal`.

For the second statement, apply the first one to `x ↦ χ (exp x)` and write
`r ^ s = exp (log r · s)` for `r > 0` (`Complex.cpow_def_of_ne_zero`, `Complex.ofReal_log`).
