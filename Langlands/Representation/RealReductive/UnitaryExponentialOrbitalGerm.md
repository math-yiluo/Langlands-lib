# Exponential transport of unitary test functions at the identity

Along the segment from \(1\) to \(z\), the logarithm has derivative
\((z-1)(1+t(z-1))^{-1}\). If \(\operatorname{Re} z\geq 1/2\), the segment
stays in the right half-plane. The fundamental theorem of calculus
recovers \(ia\) from this integral when \(z=e^{ia}\) and \(|a|<\pi\).
In a normed algebra the resolvent integrand is continuous where the
segment is invertible, and algebra homomorphisms preserve it wherever
the inverse exists.

On a sufficiently small neighborhood of zero angles every circle value
has real part at least \(1/2\) and every angle has absolute value less
than \(\pi\). Evaluation on the individual entries, followed by diagonal
embedding and conjugation, then identifies the resolvent integral of
the conjugated torus point with the conjugated imaginary diagonal in
the same angles.

Intersect the matrix image of the compact support of the group test
with the closed condition that the determinants along the segment have
norm at least \((1/2)^n\) in each factor. Every relevant conjugated torus
point is in this compact set, by determinant invariance and the scalar
bound on the segment. Continuity of the resolvent on the product of
this compact set with \([0,1]\) gives one bound for the norms of the
conjugated imaginary diagonals. Composing the smooth ambient extension
of the group test with the exponential and cutting it off by a bump
equal to one on the bounded ball gives the desired matrix test. Its
value at zero is the group test value at one.

The pointwise equality of the conjugation pullbacks gives the equality
of their group integrals for each supplied ambient measure by
`exists_unitaryExponentialOrbitalIntegralTest`.
