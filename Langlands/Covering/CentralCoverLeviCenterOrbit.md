# Finite Levi center orbits and central flows

`coverLeviCenterOrbit` sends a Levi central operator to a function on the covering by applying the operator to left increments. Its value at \(b\) is computed on the right translate by \(b\), at the identity, using the image of the Levi operator in the ambient enveloping algebra. The identity operator recovers the original function.

`CoverLeviCenterOrbitStatement` shows that a cofinite annihilating ideal makes this orbit finite dimensional. The orbit is preserved by left translations along continuous lifts of smooth central one-parameter subgroups of the infinite adelic Levi.

For the derivative along such a curve, a slice at the identity of the current right translate gives slices of nearby translates by ordinary archimedean right translation. After pullback to the Levi, central operators commute with those translations. Differentiating the curve therefore multiplies the Levi operator by the central generator given by the tangent of the curve. The generator acts on the orbit through the quotient by the kernel of the orbit map. The finite-dimensional flow theorem integrates that endomorphism and gives stability of the orbit under the full curve.
