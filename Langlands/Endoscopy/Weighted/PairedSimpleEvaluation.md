# Paired tables at simple evaluations

Take a Levi pair and restrict its common action along a local decomposition homomorphism. For existence let the local field $K$ have prime characteristic $p$. Take the invariant generators and tame resultant over a finite field $k$ embedded in $K$, with the induced embedding in the separable closure of $K$. Suppose $p$ is lattice compatible, $p$ does not divide the first Weyl group order, and the first Levi has invariant directions. A simple evaluation of the first Levi quotient then determines at least one pair of integral regular parameters with a common choice of auxiliary table in the following sense.

## Normalization

`Table.AtEvaluation` requires toral representatives on the character graph, the specified invariant coordinates on the first side, and the local shape `Table.AtPair`. When all complementary roots are units, the table is `base` with mass one, even if a Levi root is a nonunit. In the other case both sides have `SimpleRoot` at corresponding indices. The Levi roots are units, there is a transverse root pair, and the indicated root has a value in the local field of order one. For residue cardinality $q$ and degree $d$ the table is `transverse`, with mass parameter one and moment parameter $d(1-q^{-1})$. This uses the scalar from the transverse shell calculation and the scaling of a height by the degree. The definitions prescribe normalized table entries. They do not assert a formula for the unnormalized masses of arbitrary families.

## Construction and removal

`Table.exists_atEvaluation` lifts the invariant values to an integral regular parameter by the simple evaluation theorem. This step uses the finiteness of $k$ and the compatibility of both embeddings. In particular, nonzero coefficients have valuation zero. Choose a toral representative and its unique partner. The root order and fixed-orbit results in `PairedRootOrders` give the second parameter. The reduced discriminant order formula bounds the sum of the full and Levi root product orders by two.

`Table.exists_atPair` applies `auxiliaryOrders_of_bound` to the trivial induction on the first Levi. In the zero complementary order case, integrality implies that all complementary roots are units. Otherwise `transverse_of_orders` gives a transverse root. Pull it back through the signed root bijection. Equality of individual root orders transfers the unit or transverse pattern to the second side. Invariant cuts restricted to the decomposition group give rationality of both transverse root values.

Once a table satisfying the predicate is given, removal does not need the finite coefficient field hypothesis. For an invariant frame, `AtPair.removable` and `AtEvaluation.removable` apply the base and transverse comparison formulas. The specified mass is nonzero, so these tables can be removed by the paired convolution argument.
