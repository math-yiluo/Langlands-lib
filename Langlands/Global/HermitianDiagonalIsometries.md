# Adelic isometries of diagonal forms

Over a rational algebra with involution, take the algebra-valued pairing
$P(x,y)=\sum_i \theta(x_i)c_i y_i$. The group `diagonalIsometriesOver`
consists of scalar-linear automorphisms preserving the scalar extension of
this pairing. Its topology comes from the units of the endomorphism ring.
For a finite-dimensional coefficient algebra, the bilinear map is continuous
in the module topology. The closed embedding from `HermitianPairingTopology`
then gives local compactness over a locally compact Hausdorff scalar ring.

`extendDiagonalIsometry` distributes the scalar extension of a rational
linear automorphism over the coordinates, as in `HermitianPlaneBaseChange`.
On pure tensors the pairing acquires the product of the two scalar factors.
Applying tensor extensionality in both arguments proves preservation on
all vectors. The product of the real and finite adelic extensions defines
`diagonalIsometryDiagonal` with values in `adelicDiagonalIsometries`.

The rational vector image is discrete by adjoining two zero coordinates to
land in the discrete plane lattice of `HermitianPlaneRow`. Evaluation of a
rational isometry on a finite rational basis gives a continuous injection
of the rational group image into a finite product of these discrete vector
images. This proves `isDiscrete_diagonalIsometryDiagonal`.
