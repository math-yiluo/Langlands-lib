# Uniform derivatives of weighted Lie orbital integrals

The regular angle set consists of tuples with distinct entries within each
factor. The linear Vandermonde vanishes exactly on its complement.

The initial derivative estimates give an inverse-gap exponent depending on the
order. The Leibniz estimate for the weighted integral bounds its derivatives up
to order $D$ with one exponent, using bounded derivatives of the Vandermonde on
a closed ball. Finite generation of the coordinate polynomial ring as a module
over the block characteristic-coefficient algebra provides a fixed $D$.

For any coordinate word, write its differential symbol as a sum of the module
generators times characteristic-coefficient symbols. The germ intertwining in
`UnitaryLieHigherRadial` puts each characteristic-coefficient operator on the
ambient test. The differential operators from the module generators then use
only the derivative bounds through order $D$, by `CoordinateGermJetBounds`.
This bounds every coordinate component, and multilinear expansion controls the
full derivative. The resulting inverse-gap exponent is independent of derivative
order, signature, Haar measure, and test.

The inward Taylor estimate in `UnitaryLieAngleChamberBounds` removes this common
exponent on each bounded ball. Sorting the coordinates puts every regular angle
in one of the chambers, and the bound is uniform across them.
