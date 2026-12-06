# Nonvanishing sets of entire functions on `ℂ^ι` are dense

`dense_ne_zero_of_differentiable` proves that if `f : ℂ^ι → ℂ` is entire
(`Differentiable ℂ f`, `ι` finite) and `f t₁ ≠ 0` for some `t₁`, then the set
`{t | f t ≠ 0}` is dense.

## Proof

Suppose a nonempty open set `U` contains no zero-free point, so `f = 0` on `U`.
Pick `t₀ ∈ U` and restrict `f` to the complex line `z ↦ t₀ + z (t₁ − t₀)`. The
restriction `g` is entire on `ℂ` and vanishes on a neighbourhood of `0`, so by the
identity theorem for analytic functions on the connected set `ℂ`
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) it vanishes
everywhere; in particular `f t₁ = g 1 = 0`, a contradiction.

This is the density condition in `IsRestrictionOf` for the restriction of a
presentation along an entire parameter map.
