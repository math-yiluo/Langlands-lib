# Reduction of a family of lattice generators

`CrystalPeriod.LatticeColumns` records an additive reduction of a module into a vector space, compatible with a specified coefficient map. Its image must span, and the lattice must have a family of generators of cardinality equal to the dimension of the target. This is the linear algebra needed when two systems of integral period coordinates describe the same reduction.

The reductions of the generators still span after applying any surjective additive endomorphism that carries scalar multiples to scalar multiples with coefficients depending only on the scalar. Indeed, expand a preimage as a linear combination and reduce the result. For the identity endomorphism the cardinality assumption then gives a basis. `combine` evaluates a column of reduced coefficients in that basis.

For targets that are products of matrix rings, `image` transports a column span through the basis equivalence. If the transported columns are right multiples of a spanning family by a fixed matrix tuple, the transported space is exactly the image of that right multiplication. `intertwine` tests compatibility with left multiplication on the standard coordinate vectors. Finally `rightImage` extends equivariance from a spanning family by linearity and packages the resulting inclusion into the regular module.
