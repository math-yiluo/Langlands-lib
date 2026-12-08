# Regularized integrals of adjacent singleton swaps

The blocks `π_a` have size one, and the results assume a fixed
character condition (`hχ`): for chosen character data `d_a` with
characters `χ_a` and exponents `e_a`, every compact-finite vector `v`
of `π_a` satisfies `v(g) = χ_a(g) v(1)`. A size-one block need not
satisfy this condition, and without it the statements below can fail.
For indices `i`, `j` with `j = i + 1`, set
`u = s_i − s_j + e_i − e_j`. Let `f(s) ∈ I(π, s)_K` be a family whose
restriction to the compact group does not depend on `s` (`hflat`),
and fix `k` in the compact group.

- `exists_differentiable_real_adjacentSwapIntegral` (`F = ℝ`): there is
  an entire `G` such that for `Re(u) > 0` the swap integrand at `k` is
  integrable for the product of the given additive Haar measure and
  `G(s)` equals `RealRankOneMoments.chartRegularizer(u)` times the
  integral. This real regularizer depends on `u` only.
- `exists_differentiable_complex_adjacentSwapIntegral` (`F = ℂ`): the
  same with the regularizer
  `ComplexRankOneMoments.chartRegularizer (weightParity d_i d_j) u`,
  which depends on `u` and on the two weights modulo two.
- `exists_differentiable_real_adjacentSwapIntegral_of_angleIntegral`
  transports a supplied regularization of the real angle integral: if
  `r : ℂ → ℂ` and an entire `H` satisfy, for `Re(u) > 0`, that
  `θ ↦ (sin θ)^(u−1) f(0)(R_θ k)` is integrable on `(0, π)` and `H(u)`
  equals `r(u)` times its integral, where `R_θ = blockRotation n i θ`,
  then the real statement above
  holds with the regularizer `r`.

`real_adjacentSwapIntegral_eq_angleIntegral` gives the change of variables
before regularization. A sine-power formula for the real signed chart
converts the integral over the inversion coordinates to the angle integral
multiplied by the Haar scalar. Integrability of the angle integrand gives
integrability in the inversion coordinates.

Thus on `Re(u) > 0` the swap integral converges, and each regularized
compact evaluation extends from that region to an entire function.

The measurable equivalence from inversion coordinates to the field
transports the product measure to the given additive Haar measure.
Haar uniqueness relates this measure to `volume` by a constant.

In the real case the cotangent substitution contributes
\(\sin^{-2}\theta\). The restriction of the compact vector to block
rotations is a trigonometric polynomial, so the resulting integral
with weight \((\sin\theta)^{u-1}\) is handled by `RealRankOneFourier`.
`exists_differentiable_real_adjacentSwapIntegral_of_angleIntegral` carries a chosen continuation of this angle integral back to the original integral for the given Haar measure.

In the complex case the translated vector is restricted to the
adjacent rank-two subgroup. Its compact restriction is polynomial
in the unitary entries and their conjugates. Negating the rank-two
compact factor acts by the product of the two inducing signs.
`ComplexRankOneChart` uses this parity in the reciprocal Gamma
regularizer for the integral with radial weight
\((1+|z|^2)^{-u-1}\).
