# Exceptional adjunction for supported pullback

For a cartesian square of separated finite-type schemes over a field of prime
characteristic different from \(\ell\), consider a supported class
\(z\colon Rf_!\mathbf 1\to M\) with \(\overline{\mathbf Q}_\ell\) coefficients.
`homEquiv_supportedClassPullback` computes the exceptional adjoint of the
supported pullback of \(z\). It takes the ordinary pullback of the adjoint of
\(z\) to the new support and normalizes its source by the monoidal unit
isomorphism. It then applies the exceptional exchange map at \(M\).

The proof uses the mate formula for exceptional exchange from
`WeilConjectures.SmoothPurity.TraceBaseChange`. Transposing back cancels the
compact-support exchange with its inverse, and naturality moves the unit
comparison across the adjunction. If the exceptional coefficient object is
isomorphic to the unit, exchange is invertible, and ordinary pullback
is injective on endomorphisms of the support unit, this formula makes
supported pullback injective. This is `supportedClassPullback_injective`.
