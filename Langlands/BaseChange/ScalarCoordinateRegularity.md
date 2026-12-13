# Regularity in scalar coordinates

`scalarCoordinateCharpoly` proves `ScalarCoordinateCharpoly F L`. Suppose
$L/F$ is a field extension, $A$ is a matrix on $F^r$, $B$ a matrix on
$L^d$, and $q:F^r\to L^d$ a surjective $F$-linear map with $qA=Bq$.
Then the characteristic polynomial of $B$ divides that of $A$ mapped to
$L[X]$. This is the quotient formula for characteristic polynomials applied
after extending scalars.

The proof uses the matrix $P$ with columns $q(e_j)$. Its action on vectors
from $F^r$ agrees with $q$, so it is surjective over $L$. Testing the
intertwining relation on the standard vectors gives $P A_L=B P$.
The kernel of $P$ is invariant under $A_L$. The first isomorphism theorem
identifies the induced endomorphism of the quotient with $B$ by conjugation.
The factorization
`FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`
then gives divisibility.

In `regularSemisimple_scalarCoordinate`, the map $q$ is a projection from
an $F$-linear decomposition into a product of vector spaces over extension
fields. This situation arises from the action in `IntegralTorsionCentralizer`.
The characteristic polynomial of each factor divides a separable polynomial
when the original element is regular semisimple. Thus the factor is regular
semisimple over its field.
