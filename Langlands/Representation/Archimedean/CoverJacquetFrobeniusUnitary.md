# Smooth Frobenius surjectivity at an imaginary exponent

Let \(L\) be the Frobenius evaluation map from smooth sections of the minimal
induction at the Hermitian-dual exponent to the unitary Hilbert space. Assume
that this exponent equals its Hermitian dual. The invariant compact Haar pairing
and the Hilbert graph argument then give a bounded lift \(B\) to the compact
\(L^2\) realization, equivariant under the covering maximal compact.

`exists_frobeniusSectionEvaluation_of_imaginary` takes a smooth compact inverse
orbit \(u(k)=\pi(k^{-1})u(1)\). Each compact left word derivative of \(u\)
is again an inverse orbit. `frobeniusLpLeftDerivatives` evaluates these
derivatives at the identity and applies \(B\), giving the \(L^2\) left
derivatives of \(B(u(1))\).
`CoverCompactL2DerivativeRepresentatives` gives a smooth representative.
The compact covariance of the \(L^2\) class gives a vector in the compact
picture, which extends to a normalized smooth section \(F\) of the minimal
induction. The graph pairing then gives \(L(F)=u(1)\).

`surjective_frobeniusSmoothLift_of_imaginary` applies this construction to the
compact restriction of a section for a parabolic pair with zero split part
and whose covered Levi is the full covering group. The section covariance
recovers the values on the whole group from the value at the identity, so
the constructed \(F\) maps to the given section.

This is the imaginary-exponent case of the smooth quotient argument for
Bernstein–Krötz, *Smooth Fréchet Globalizations of Harish-Chandra Modules*,
§§10–11. The proof uses the invariant Hilbert pairing and compact derivative
regularity at the self-dual exponent.
