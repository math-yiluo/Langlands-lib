# Translation of integrated traces by scalar elements

`HasTraceOn π H μ f c` says that the operator `x ↦ ∫_H f(h) π(h) x dμ(h)` is trace class with
trace `c`. The module proves how this predicate behaves under left translation by an element
acting by a scalar. It imports the module `Bridge.BasicLineTrace`, whose theorem
`HasTraceOn.unique` (the trace is unique) is used together with the translation rule.

## Declarations

- `HasTraceOn.mul_left_translate`: let `z ∈ H` act by a scalar, `π(z) x = c₀ x`, and let
  `μ` be left invariant. If `f` has trace `c`, the left translate `g ↦ f(z⁻¹ g)` has trace
  `c₀ c`. Since `π(h) = π(z) π(z⁻¹ h)`, the integrand of the translate at `h` is `c₀`
  times the integrand of `f` at `z⁻¹ h`. Left invariance gives integrability
  (`Integrable.comp_mul_left`) and the value of the integral
  (`integral_mul_left_eq_self`). The integrated operator is therefore `c₀ T`, where `T`
  is that of `f`. It is trace class with trace `c₀ c` by `isTraceClass_smul` and
  `operatorTrace_smul`.
