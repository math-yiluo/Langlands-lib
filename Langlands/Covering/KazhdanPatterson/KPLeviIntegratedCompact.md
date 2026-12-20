# Compact integrated actions and finite measure averages

`HasCompactIntegratedAction` requires that the integrated action of each
integrable continuous compactly supported complex function be compact. The
representation preserves norms and has strongly measurable orbits. This is
an internal sufficient hypothesis for compactness in the product construction
of `KPLeviActionAverage`.

For a regular measure on a normal, weakly locally compact R₁ space with its
Borel σ-algebra, `integrable` extends the hypothesis to all integrable complex
functions. Approximate in L¹ by continuous compactly supported functions.
Linearity under the integral and `integratedIsometricAction_norm_le` bound the
operator norm of the difference by the L¹ error. Compact operators form a
norm closed set.

For a σ-finite reference measure, `average` applies this result to the
Radon–Nikodym derivative of a finite absolutely continuous measure. The
change of measure formula identifies the resulting operator on each vector
with `blockActionAverage`.

Finally, `map_average` assumes the reference measure is left invariant and
nonzero. Push forward an s-finite left invariant measure along a surjective
measurable group homomorphism. This preserves left invariance, so the image
measure is absolutely continuous with respect to the reference measure by
`absolutelyContinuous_of_isMulLeftInvariant`. Every finite measure dominated
by the original measure therefore gives a compact average on pushforward,
even when the whole image measure need not be finite on compact sets.
