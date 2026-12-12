# Positive Schwartz majorants for the spherical weight

`IsSmoothMajorizingSequence` records pointwise domination by an increasing
sequence of nonnegative smooth tests. Each mixed derivative has compact
support and its norm is bounded by a multiple of the weight uniformly
in the sequence.

Let `W` be a nonnegative continuous weight with two-sided compact
translate bounds. Use the same nonnegative kernel of Haar mass one for
both convolutions. On the compact sampling sets for this kernel, a single
constant `C` compares `W(y⁻¹ * g * z)` with `W(g)` in both directions. Smooth
`C * W` times an increasing compact cutoff. The convolutions are nonnegative
and increasing. For each `g`, one cutoff equals one on the entire sampled
set. Comparison with the constant input `W(g)` gives a convolution value
at least `W(g)`.

Every mixed derivative is a two-sided convolution with differentiated
kernels. Its norm is bounded by `C² * W(g)` times the two absolute kernel
masses. The constant is independent of the cutoff. Each derivative is
also continuous and compactly supported, so all weighted suprema of each
individual test are finite.

For `W = Ξ (1 + σ)⁻ʳ`, choose `r` at least zero and at least each exponent
in the prescribed finite list of Schwartz seminorms. The weight in an
individual seminorm times `W` is then at most one. This yields
`HasSchwartzMajorizingSequence` for the spherical weight with that
exponent.

`exists_normalizedAbsoluteCartanOrbitalIntegral_sphericalXiWeight_bound`
uses the finite family of seminorms from the order-zero estimate in
`InvariantIntegralRegularityRankOneStatement`. Applying the majorant
transfer gives a spherical-weight exponent for which the absolute
orbital integral converges at every regular element of the chosen
Cartan, with a uniform bound after normalization.
