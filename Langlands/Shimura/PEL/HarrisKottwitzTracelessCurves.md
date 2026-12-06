# Determinant-one exponential curves in the Harris signature product

The continuous homomorphism `harrisSignatureDetOneInclusion` includes the
determinant-one unitary group at a place and fills the other coordinates with
identities. It uses `harrisSignatureProductEquiv` to assemble the matrices into an
element of the Harris unitary group.

The corresponding Lie inclusion `harrisTracelessPlaceLieInclusion` inserts a
traceless matrix at the place and zero elsewhere. A matrix from the real
determinant-one Lie algebra is skew-adjoint for the local signature form, so
the included matrix family belongs to the Harris real form.

The theorem `harrisSignatureDetOneInclusion_lieCurve` identifies the included
determinant-one exponential with the Harris exponential of the included
direction. At the chosen place the matrix of each curve is \(\exp(tX)\).
Elsewhere the direction is zero and the matrix is \(\exp(0)=1\).
This equality identifies the curves used to differentiate the restricted and
original actions.
