# Comparing two realizations of a disc homomorphism

To compare the morphisms underlying Ngô §3.11 after a field extension,
one can compute them in common coordinates on affine tests. The source
and target groups in this comparison are affine. No choice of coordinates
on their Lie algebras is necessary.

`PointSquare.change` composes the two coordinate isomorphisms with a
commuting pair of natural isomorphisms. `PointSquare.comparison` uses
`AffinePointComparison.iso` to recover an isomorphism of group schemes
from two presentations of the same functor. Its formula on points follows
by cancelling the second coordinate isomorphism with its inverse.

`PointSquare.comm` checks equality of two homomorphisms by composing
their values on affine tests with the final coordinate isomorphism.
In these coordinates both values are given by the same transformation.
Applying `DiscMapExtension.transport` to this square gives
`PointSquare.transport`, which changes the realization of a homomorphism
over the larger disc while retaining the comparison with the original one.
