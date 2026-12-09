# Composition with analytic maps

For `Φ : ℂ^τ → ℂ^σ` analytic at the origin with `Φ 0 = 0`, `analyticComp Φ F` is the convergent
power series of `z ↦ F (Φ z)`, taken from the Taylor expansion of this analytic function.

## Main results

- `eval_analyticComp_eventuallyEq`, `analyticComp_eq_of_eval`: the defining property near the
  origin, and uniqueness.
- `analyticComp_add`, `analyticComp_mul`, `analyticCompHom`: composition is a ring homomorphism
  between rings of convergent power series.
- `polyComp`, `analyticComp_coe`, `analyticCompHom_polynomialToConvergent`: for a polynomial
  map, composition sends polynomials to their composites with the map.
- `map_analyticCompHom_le`: if a polynomial map sends an ideal `J` into `J'`, composition sends
  `J O` into `J' O`.
- `eval_rename`: evaluation of a series with renamed variables.
- `eventually_eval_eq_zero_of_mem_map`: every element of `J O` vanishes on the zero set of `J`
  near the origin.
