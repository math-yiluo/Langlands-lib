# Uniqueness of the unramified Steinberg parameter

For a finite extension \(F/\mathbb Q_p\) and a positive rank \(n\), the smooth
complex representation `unramifiedSteinbergFactor F z n hn` is the centered
Steinberg twisted by the determinant character with uniformizer value
\(z\in\mathbb C^\times\). The theorem `unramifiedSteinbergParameter_eq_of_equiv`
recovers \(z\) from the representation up to equivalence.

The proof uses the basic rotation coset of the standard Iwahori. Its support
consists of regular elliptic elements by `iwahoriRotationElliptic`.
The centered Steinberg character has the constant value \((-1)^{n-1}\) there.
Integrating against the mass-one test for spherical Haar measure gives the
same sign. The determinant has order one on the coset, so
`distribution_twist_rotationCosetTest` multiplies this trace by \(z\).
Equivalent admissible representations have equal character distributions,
and cancellation of the sign gives equality of the two parameters.
