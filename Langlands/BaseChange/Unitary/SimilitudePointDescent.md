# Descent of similitude points from the algebraic closure

The geometric centralizer comparisons in stable base change need descent to
points over the local test field. This module uses the actual affine point
coordinates and the fixed-field theorem for an algebraic Galois extension.
In characteristic zero the algebraic closure of the test field is such an
extension. The coordinate values of a fixed point therefore lie in the test
field. The injectivity of the coefficient inclusion gives all the algebra map
laws for their unique preimages, and the affine coordinate equivalence
reconstructs the descended point.

The proof is the algebraic-closure variant of `GaloisPointDescent`. It keeps
the original ground field of the scheme while descending along an extension
of the test field. Continuity of a descended map follows by testing every
regular-function value and using the induced topology of the coefficient
inclusion. The application is the local centralizer comparison that precedes
the deformation on printed pp. 291–293 of Clozel, *The fundamental lemma for
stable base change*, Duke Math. J. **61** (1990).
