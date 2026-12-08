# The real rank-one angle integral for smooth amplitudes

The real compact-picture kernel has weight `(sin θ)^(u-1)` on `(0, π)`.
On `[0, π/6]` put `t = 2 sin θ`. The Jacobian, after extracting the
constant `1/2`, is `(1 - (t/2)^2)^(-1/2)`. The weight and the constant
in the Jacobian give `(1/2)^u t^(u-1)`. Reflection in `π/2` gives the
same weight at the other endpoint, applied to the reflected amplitude.

The change of variables identifies the two endpoint integrals with truncated
Mellin transforms for `Re(u) > 0`. The endpoint amplitudes have the same
order of differentiability as the original angle amplitude because their
coordinate map and Jacobian are smooth on `[0,1]`.

The decomposition allows Banach-valued amplitudes and specializes to
`angleTransform` by applying it to the translated scalar amplitude
`θ ↦ F (θ + a)`.
