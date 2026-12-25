# Proof of the two diagonal laws

`diagonalGerms` combines two applications of the local orbital quotient.
In `Germs.stableDiagonalGermIndependence` the linear section in
`shalikaCoordinates` assigns a test to a vector $z$ of desired basis values.
Apply `shalika_expansion` to that test to realize the sum on a neighbourhood.
If its sum agrees with the sum for $z'$ on the detecting set near the class,
`shalikaCoordinates` recovers the values $z'$ on the very same test. Evaluating
the section on the basis gives $z=z'$. Equality of vectors immediately implies
equality of the sums.

For a linear form $C$, apply the same recovery equivalence with the vector
$C(b_j)$. Both evaluation at the given test and $C$ are linear forms on the
local dual. `Module.Basis.ext` therefore promotes equality on the basis to equality
on every distribution. Restricting the latter equality to the basis gives
the converse.

`Germs.diagonalGermIndependence` applies `rationalGermSupport` to the
ordinary full basis. Every projected evaluation lies in the local dual by
the range clause of `IsGerm`, so all coordinates outside the rational class
are zero. On that class the restricted coordinates are exactly `shalikaCoord`
in the subbasis. Substitute this equality and apply the preceding calculation
with the ordinary quotient. No relation between stable and ordinary orbital
integrals enters the proof.
