# Rational pieces of a weight decomposition

`Splitting` packages the internal weight decomposition after extension from $F$ to $K$, with finite support in the roots and zero. The one-dimensionality condition applies only to roots. The following linear algebra gives the rational decomposition needed in the change of Weil index.

`proj` is the projection supplied by the internal direct sum. To prove `act_proj`, check equivariance on each summand and use additivity. Restriction of these projections to $1\otimes V$ gives `coord`. In `descend`, a fixed tensor has fixed coefficients in the scalar extension of a basis. Infinite Galois theory puts each coefficient in $F$. Thus an equivariant family of components comes from a rational vector by summing it and descending (`realize`). The coordinates determine the vector by `coord_ext`. Every root projection is nonzero on some rational vector, since these span after scalar extension.

For any Galois-invariant assignment of weights to a finite index set, `piece_internal` cuts a vector into the corresponding rational pieces by retaining just the components of one index at a time. Disjoint supports give independence. Likewise `scale` descends equivariant diagonal multipliers and uses injectivity in finite dimension to get an automorphism when all relevant multipliers are nonzero.

For a form pairing only opposite weights, `pairing` expands its value over the splitting field as a single sum. It follows that the pieces are mutually orthogonal when the assignment also identifies opposite weights. These are direct arguments for use with the adjoint representation.
