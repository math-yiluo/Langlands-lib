# The moving Cartan cutoff on \(L^2\)

For \(\varepsilon>0\), the exterior cutoff of
`Langlands.Representation.RealReductive.CartanWaveCutoff`, its slope, and
its derivatives in the sum-of-squares directions are bounded continuous
real functions. The direction indices run over the horizontal and
compact orthonormal bases. The horizontal derivative is the slope times
the corresponding radial derivative, whose absolute value is at most
one. Compact directions give zero.

On complex \(L^2(G,\mu)\), multiplication by the cutoff is differentiable
in time in operator norm. Its derivative is multiplication by the
negative slope. This follows by composing supremum-norm differentiation
of the translated transition profile with `boundedRealMulL2`.

The absolute integrated flux is bounded by the sum of the velocity and
weak derivative energies weighted by the slope. The proof writes the
flux as the integral of the pointwise flux, uses the pointwise Cartan
speed estimate, and then uses the weighted quadratic form formula. Any
measure with measurable open sets suffices for this estimate.
