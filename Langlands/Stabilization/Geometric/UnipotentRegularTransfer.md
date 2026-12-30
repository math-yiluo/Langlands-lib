# Regular transfer rows on common ambient classes

Arthur, *A stable trace formula I*, §1, pp. 17–19, uses regular orbital
integrals in the comparison of distributions and their transfers. The
change of places in §10, pp. 139–140, motivates comparing the factors
at the original places separately. This module gives a finite sum
calculation for the two routes to a regular stable sum.

`RegularOrbit.TransferRow` records rational representatives and factors
in classical orbital coordinates. `localRow` uses the full factor in
`PlaceMatching`, including the ratio of discriminant weights. `infiniteRow`
uses the product of these factors and the product of the local sets of
representatives. A direct stable sum uses `direct` with all factors one.

`finite_sum` and `infinite_sum` apply the classical matching equations
deduced from `MatchesLocal`. Each requires a bijection from the indices
of the sum being evaluated to the rational representatives in the stable
class and the stated change of orbital integral by a common scalar.
Reindexing the classical stable sum gives the scalar times the transfer
row on the source test. The infinite formula uses the joint integral.

For a map of source representatives to ambient rational classes, `mass`
sums the full factors times the individual orbital descent scalars over
one fibre. `regroup` partitions the sum by that map when the orbital
integrals descend with those scalars. `compare` uses the union of the two
finite images, allowing empty fibres, and assumes the specified proportionality
of the resulting masses only there. `product_mass` expands a product of
finite sums and identifies simultaneous equalities with equality of tuples.
Thus the infinite mass calculation needs only the separate maps and scalars
when they act coordinatewise, even for a joint test.

These results require the orbital descent and factor comparisons as inputs.
They apply to the strongly regular rows of the given matching matrices.
