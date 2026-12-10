# Real coordinates for the last-row hemisphere

For the last-row map of \(U(m+1)\), the base point of the sphere in
\(\mathbb C^{m+1}\) is the last coordinate vector. The real orthonormal
coordinates are the real and imaginary parts in each complex coordinate.
`unitaryLastRowSphereCoordinates` puts the real part of the last coordinate
first. The remaining coordinates are ordered by `unitaryLastRowBasis`,
with two coordinates per off-diagonal entry and one for the imaginary
part of the last entry.

The equivalence preserves Lebesgue measure. Its proof uses the real
orthonormal basis of the complex Euclidean space, followed by the
volume-preserving identification of real Euclidean coordinates with the
ordinary product. The reindexing puts the first coordinate at `none`.
Splitting the product measure on `Option` separates the `none` coordinate.
This realizes the real linear splitting used by `PolarSphereRatioChart`
in the last-row geometry.

The last row of the identity is the base point. Its split coordinates
are \((1,0)\), so the density of the sphere ratio chart at zero is one.
For the horizontal Lie algebra inclusion the split coordinates of the
last row are \((0,x)\), with \(x\) expressed in the basis above. The
matrix exponential has identity derivative at zero, so the two
coordinates of its last row have derivative \(x\mapsto(0,x)\).
Since the first coordinate equals one at the base point and the other
coordinates vanish there, division by the first coordinate gives a
continuously differentiable map with identity derivative at zero.
Continuity also keeps the last row in the positive hemisphere near zero.
