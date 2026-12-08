# Connected real points of \(\mathrm{GL}_n(\mathbb C)\)

`glComplexConnectedRealPoints` proves `GLComplexConnectedRealPointsStatement`
for every natural number \(n\). The embedding into the units of the complex
matrix algebra is the identity, and the hull is the full group of units.

For an invertible matrix \(u\), set \(L(z)=1+z(u-1)\) and form the polynomial
\(P(X)=\det L(X)\). Evaluation commutes with the determinant. Since \(P(0)=1\),
its root set is finite, and both \(0\) and \(1\) belong to the complement.
The complement is path connected because \(\mathbb C\) has real dimension two
and the excluded set is countable. The matrices \(L(z)\) are invertible on
this complement. They give a continuous map into the hull, using the
open embedding of units into the matrix algebra to check continuity.
Its preconnected image contains both the identity and \(u\). Thus every point
of the hull belongs to the identity component, which implies the
polynomial-vanishing condition.

The matrix group is the complex general-linear example in Wallach,
*Real Reductive Groups I* (1988), §2.1.2.
