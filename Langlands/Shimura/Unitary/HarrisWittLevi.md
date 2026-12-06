# The split centralizer of the Harris matrix pair

The map `harrisWittProjection` reads the distinguished matrix in
Witt coordinates. The Lie subalgebra `harrisWittLevi` is the centralizer
of the distinguished split element. Its distinguished matrix has
entries only between equal weights. Thus it preserves the two isotropic
lines and the middle coordinates separately. There is no restriction
on the other places or on the similitude coordinate.

The integral eigenspaces of the split adjoint operator span the full
Harris Lie algebra. The distinguished factor has the matrix-unit
eigenvectors, and elements with zero distinguished coordinate have
weight zero. A strictly positive eigenvector belongs to
`harrisWittPositive`. Multiplication by matrices supported on equal
weights preserves the positive support on either side, so the Levi
normalizes the positive Lie subalgebra.

For a finite set of places, `exists_harrisWittCenterProjection` applies
the parabolic centre projection to this split element and centralizer.
The action `harrisWittCoinvariantLie` is the descended centralizer
action on positive coinvariants. A projected central element acts there
by the scalar of the original central element when the original action
has the specified infinitesimal character.
