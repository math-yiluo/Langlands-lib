# Euler factors of the finite-place flat spherical integral

`KPFinitePlaceSphericalEulerIntegralStatement` evaluates the local factor
of the standard intertwining integral at a tame finite place of a number
field containing the required roots of unity. The hypotheses include the
prescribed inverse-pairing values on the Steinberg torus defects and a
normalized integral splitting. The local Weyl representative and the
evaluation point lie in the lifted level. The vector is fixed by that
level and its scalar value at the identity is one. Its inducing datum is
canonical tame and its central character is the restriction of the
untwisted adelic inducing character. With integer-ring volume one and a
strictly positive twisted real exponent on each inversion root, the
integral is absolutely convergent and equals the product of those finite
spherical root factors of the twisted character.

The local twist is canonical tame and unramified by
`kpFinitePlaceSphericalTwist`. The adelic exponent gives the norm of the
root character at the uniformizer. The norm is an inverse residue
cardinality raised to the positive twisted root exponent, giving the
local convergence inequality. The tame Hilbert symbol is trivial on pairs
of integral units. It is detected by an integral unit if the valuation of
the other entry is not divisible by the covering degree. These properties
allow the spherical integral formula of `kpFinitePlaceSphericalIntegral`.
The comparison of the two coefficient conventions identifies its local
spherical factors with those in `exists_hasProd_kpNumberFieldSphericalRootFactors`.

This evaluation combines the spherical intertwiner of Kazhdan and Patterson,
*Metaplectic forms*, Proposition I.2.4, with the local factors of the
adelic integral in §II.1, pp. 109–112.
