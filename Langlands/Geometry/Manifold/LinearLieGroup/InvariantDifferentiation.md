# Invariant differentiation and Haar integration on a linear Lie group

The module `Langlands.Geometry.Manifold.LinearLieGroup.InvariantDifferentiation`
implements differentiation of ambient smooth functions along one-parameter
subgroups. Let `A` be a complete normed real algebra, `G` a subgroup of its
units, and `L` a real submodule with `IsExpLieAlgebra G L`. The operator
`leftInvariantDeriv X F` evaluates the real Fréchet derivative of `F` at
`x` in the direction `x * X`. The smoothness of this operator on a smooth
`F` follows from smoothness of the derivative and of multiplication.

`hasDerivAt_exp_right` applies Mathlib's derivative of the exponential along
a real line and the chain rule to identify the operator restricted to `G`
with the derivative along `t ↦ g exp(tX)` for `X ∈ L`. If the restriction of
`F` vanishes on a neighbourhood of `g`, its composition with this curve
vanishes near `t = 0`. The derivative is then zero, giving
`tsupport_leftInvariantDeriv_subset` for the topological support on `G`.

For integration, the measure is right invariant and finite on compact sets,
on a Borel measurable `G`. In `integral_leftInvariantDeriv_eq_zero`, the
right translates of `F` all have the same integral. For `t` near zero, the
translated derivatives are bounded by one constant on the compact image of
`tsupport (F ∘ val) × [-1,1]` under `(g,t) ↦ g exp(tX)⁻¹`. They vanish outside
that image. Mathlib's dominated differentiation theorem therefore gives the
integral of the derivative as the derivative of the constant integral.
Applying this to the product `F * H` and using the product rule proves
`integral_leftInvariantDeriv_mul`. Compact support of `F` on `G` suffices
for both terms of the product rule to be integrable.
