# Coordinates of definite real similitudes

In the all-positive signature, the diagonal Hermitian form is the identity,
so `signatureAdjoint_definite` identifies its adjoint with conjugate transpose.
For a matrix similitude of positive rank, a diagonal entry of the similitude
equation expresses its multiplier as a sum of squared absolute values. The
multiplier is a unit, so this sum is positive.

`definiteRealCoordinates` uses the square root of the multiplier as the
positive scalar. The unitary component is obtained by dividing the matrix by
that scalar. Continuity follows from the continuity of the multiplier, square
root, and the operations on units. The affine point comparison and the
involution-preserving algebra chart transport this product to the given
similitude scheme. `definiteRealCoordinates_scalar` computes the image of the
scalar torus. It gives the scalar itself in the first factor and the identity
matrix in the second.

The local product is derived from the similitude equation and the positive
scalar splitting in `SimilitudePositiveScalarProduct`. It supplies the compact
real group and the central real parameter used in the global test setting of
Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de
base stable*, Duke Math. J. 61 (1990), § 6, pp. 528–529.
