# Tensor coordinates for restricted similitude points

Points of the affine Weil restriction of the scalar extension have
coefficients in the tensor product of the extension with the test
algebra. `restrictedPointsEquiv` composes `AffineWeil.unitGroundPointsEquiv`
with the represented similitude coordinates and exchanges the factors.

The coefficient naturality follows from affine Weil restriction and
base-change naturality. Exchange of the factors takes the left tensoring
of a test-algebra map to its action on the first factor, as is verified on
pure tensors and extended by additivity.

The same exchange puts the Galois action on the extension factor. The
unit of restriction becomes the inclusion of the test algebra into the
tensor product.
