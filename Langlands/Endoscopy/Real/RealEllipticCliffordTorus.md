# The spin torus on complex points

For nonzero \(m\), let \(t\) be a complex point of the torus with character
lattice `EllipticSpin.X m`. Write \(a_i\) for its values on `axis i` and
\(z\) for its value on `halfSum m`. Evaluating `square_halfSum` gives
\(z^2=\prod_i a_i\).

`EllipticClifford.embed` sends this point to the pair
\[
 \left(z^{-1}\prod_i(1+(a_i-1)L_iR_i),
       \operatorname{diag}((a_i)_i,(a_i^{-1})_i)\right).
\]
Here \(L_i,R_i\) are the isotropic Clifford generators of
`RealEllipticPlaneLift`. The formula comes from matching the reversion norm of
the plane product with the square of the half-spin character. It realizes the
abstract torus of `RealEllipticSpinStatement` in the Clifford model used for
`EllipticExponential.Covers`.

Both components are multiplicative. In particular the first component is a
unit, with inverse obtained by evaluating at the inverse point. It is fixed
by the grade involution and has reversion norm one by the plane product
calculation. The determinant of the diagonal action is one by cancellation
on each pair. Intertwining follows first on individual coordinate vectors
by `partial_gen`, then on every vector by linearity. This gives the
homomorphism to `Spin m` and computes its vector matrix.

The square-root description proved in `RealEllipticSpinProof` supplies a
point with all \(a_i=1\) and any prescribed scalar square root of unity as
\(z^{-1}\). Thus the image contains every scalar lift, accounting for the
whole vector kernel by `EllipticClifford.kernel`. Together with the isometry
and determinant properties of the cover, this gives `vectorTorus`.

Finally, a point mapping to the identity has all \(a_i=1\) by its diagonal
entries. The plane product is then one, so injectivity of the scalar map to
the Clifford algebra forces \(z=1\). Uniqueness in the square-root
description gives the identity point. This proves `embed_injective`.
