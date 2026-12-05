# Smoothness, the identity theorem and a Wronskian criterion for entire functions

Module `Langlands.Analysis.SeveralComplex.EntireIdentity`, namespace
`Langlands.Analysis.SeveralComplex`.

`E` is a complex normed space. "Holomorphic" means `Differentiable ℂ` on all of `E`.

## Results

- `contDiff_of_differentiable`: if `E` is finite-dimensional and `f : E → ℂ` is holomorphic,
  then `f` is `ContDiff ℂ n` for every natural number `n`.
- `eq_zero_of_eventuallyEq_zero` (**identity theorem**): if `f : E → F` is holomorphic, `F` a
  complex Banach space, and `f` vanishes on a neighbourhood of one point `c`, then `f = 0`.
- `dense_ne_zero`: if `f : E → ℂ` is holomorphic and not identically zero, then the set
  `{x | f x ≠ 0}` is dense in `E`.
- `eq_zero_of_mul_eq_zero`: if `p : E → ℂ` is holomorphic and not identically zero, and
  `g : E → ℂ` is continuous with `p x * g x = 0` for all `x`, then `g = 0`.
- `mul_eq_mul_of_wronskian_eq_zero` (**Wronskian criterion**): let `f, g : E → ℂ` be holomorphic
  with `f x₀ ≠ 0`, and suppose that `f x * Dg(x) v = g x * Df(x) v` for all `x` and `v`, where
  `D` is `fderiv ℂ`. Then `f x₀ * g x = g x₀ * f x` for every `x`, that is, `g` is the constant
  `g x₀ / f x₀` times `f`.

## Proofs

- Smoothness, by induction on `n`. The step uses `contDiff_succ_iff_fderiv_apply`: it suffices
  that `f` is differentiable and that each directional derivative `x ↦ fderiv ℂ f x y` is
  `C^n`. That map is holomorphic by `differentiableOn_fderiv_apply` (module
  `Langlands.Analysis.SeveralComplex.LineDerivative`), so the induction hypothesis applies.
- Identity theorem. Fix `x` and restrict `f` to the complex line `t ↦ c + t • (x - c)`. The
  restriction is a holomorphic function of one variable on `ℂ`, hence analytic, and it vanishes
  near `t = 0`. Mathlib's `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` on the
  connected set `ℂ` makes it vanish at `t = 1`, so `f x = 0`.
- Density. If an open nonempty set `U` missed `{f ≠ 0}`, then `f` would vanish on `U`, hence
  everywhere by the identity theorem.
- `eq_zero_of_mul_eq_zero`. The continuous functions `g` and `0` agree on the dense set
  `{p ≠ 0}`, so they are equal.
- Wronskian criterion. Put `Q = f x₀ • g - g x₀ • f`; then `Q x₀ = 0`, and it is enough to show
  `Q = 0`. Choose a ball `B` around `x₀` on which `f` does not vanish. On `B` the quotient
  `Q / f` has derivative
  `(f · DQ - Q · Df) / f² = f x₀ (f · Dg - g · Df) / f² = 0`, so it is constant on the convex
  set `B` (`IsOpen.is_const_of_fderiv_eq_zero`) and equal to its value `0` at `x₀`. Hence `Q`
  vanishes on `B`, and everywhere by the identity theorem.

## Provenance

Internal. These are standard facts of several complex variables (holomorphic functions are
smooth, the identity theorem, and the vanishing of a Wronskian forces proportionality on a
connected domain), proved here for entire functions on complex normed spaces from Mathlib's
one-variable results applied along complex lines. They support the proof of
`Langlands.AbelianScheme.ComplexTorusThetaEmbeddingStatement` (modules under
`Langlands.AbelianScheme.ThetaFunctions`), where theta functions are compared through their
products and derivatives.
