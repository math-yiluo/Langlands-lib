# A rational presentation for an adjacent normalized operator

For adjacent blocks \(i,j\), put \(x=s_i-s_j\) and \(z=q^{-x}\).
The Mœglin–Waldspurger normalization \(N=r^{-1}M\) has the single pair
factor \(r=P(q^{-1}z)/(P(z)c z^k)\). Here \(P\) is the inverse
Rankin–Selberg L-polynomial of the pair, and \((c,k)\) gives its epsilon
monomial. See §I.1, p. 607 of Mœglin and Waldspurger, *Le spectre
résiduel de GL(n)*, and the normalization defined in `Normalized.lean`.

The regular coordinate `sliceSpectralPower T k` evaluates the
one-coordinate unramified character at the \(k\)-th power of a
uniformizer. On complex parameters it has value \(z^k\). Substituting
in the two polynomials and the epsilon monomial gives regular functions
with values \(P(q^{-1}z)\) and \(P(z)c z^k\). Character pullback along
the parameter difference gives their full-parameter realizations.

`RationalFamily.adjacentNormalization` multiplies the denominator of
the unnormalized presentation by \(P(q^{-1}z)\) and both numerators by
\(P(z)c z^k\). The compact chart identity is preserved by linearity,
and multiplication by a regular scalar preserves polynomiality. In
the convergence half-space, the unnormalized denominator is nonzero.
The real ray in the active slice meets that half-space at infinitely
many shifted spectral points. A nonzero \(P\) avoids zero at some
such point, which supplies a nonzero value of the new denominator.

For certified inversion pair factors, the L-polynomial of the single
inversion is nonzero. The resulting presentation satisfies the
everywhere denominator-cleared normalization identity for the same
pair factors and self-dual unnormalized presentation. It is regular
at some point of the active slice.
