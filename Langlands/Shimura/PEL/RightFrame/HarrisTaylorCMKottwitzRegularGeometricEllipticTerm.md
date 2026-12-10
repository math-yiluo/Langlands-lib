# Cancellation of the compact real mass in an elliptic geometric term

`RegularGeometricEllipticTermStatement` assumes a compact real reference
centralizer slice and a finite centralizer quotient at the reference. It
uses the right-invariant split ambient Haar measure and a geometric lift
whose rational quotient has the same total mass as at the reference.
The statement supplies right-invariant Haar measures and compatible
quotients at \(p\) and away from \(p\). For a split test with continuous
real factor, the geometric summand is the product of the finite
centralizer covolume, the real ambient conjugacy integral on the norm-one
group, and the two finite orbital integrals.

The proof uses `regularGeometricTermDecomposition` to express the summand
using the rational quotient mass and three orbital integrals.
`sliceCovolumeFactorization` expresses the reference rational mass as
the product of the compact real centralizer mass and the finite
centralizer quotient mass. The real transport preserves total mass by
pushforward. A constant normalizing function given by the inverse of
that positive finite mass identifies the real orbital integral times
the mass with the integral of the conjugacy function over the ambient
norm-one group. Substituting these identities gives the formula.

The identity follows from the volume and orbital integral factors in
Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), equations (4.1) and (5.1),
pp. 660–662, with the compact real mass included in the real conjugacy
integral.
