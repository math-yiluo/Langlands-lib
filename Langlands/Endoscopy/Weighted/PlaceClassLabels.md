# Class invariants on a product of chamber tables

Suppose the class coefficient at each place is the value of the same
additive character $\chi$ of an abelian group $Z$ on a local invariant in
$Z$. `LocalFactor.originalProducts` constructs the corresponding data for
the whole original row of `PlaceChamberCells`. It takes the local maps and
their evaluation identities as input.

`ClassLabels` combines the finite spaces of `CompactCellLabels` with a class
invariant, its character identity and the value of the common discriminant
factor. Under products the label spaces form Cartesian products and the
class invariants add. Thus the class coefficients multiply, by the character
law. The discriminant factors also multiply. The point of mass one has
invariant zero and common factor one.

At an auxiliary place, transport `globalLabels` along the equality of the
measured blocks from `LocalFactor.represents`. Recursion over the remaining
places constructs the labels of a nonempty auxiliary product. In the
singleton case the formula for the product of the factors drops a trailing
one. For an empty list use the point. Finally take the product with the
retained place on the left. The resulting common factor is the half-density
at the retained place times the product of the auxiliary half-densities.

`ClassLabels.residual` removes the class character from the density as in
`TwistedCellCounts`. The remaining mass at a lattice hit is the cardinality
of the product label space multiplied by $bq^r$ and the common factor.
