# Smoothness in the linear coordinates of the Harris similitude group

`harrisSimilitudeFunctionBridge` proves `HarrisSimilitudeFunctionBridge`. The
comparison uses the realization in the product of the real algebra and the
real multiplier line. The underlying algebra coordinate determines the
multiplier by the similitude relation `x σ(x) = ν · 1`. A real linear left
inverse of the scalar embedding therefore extends the multiplier as a
quadratic function of the algebra coordinate.

At a real point `g₀`, multiply the extended pair by the ambient realization
of `g₀⁻¹`. On an open neighbourhood of the coordinate of `g₀`, this map
takes values in the domain of the local logarithm. Applying that logarithm
and projecting to the Lie algebra extends the exponential chart at `g₀`.
For a smooth function `f` on the group, the function `X ↦ f(g₀ exp X)` is
smooth on the Lie algebra by smoothness of the exponential and multiplication.
Composing it with the extended chart gives the local smooth function required
by `IsSmoothReal`.
