# Scalar comparison for group cohomology

Let \(K \to L\) be an extension of fields and \(G\) a group. Restriction
of scalars on \(L[G]\)-representations commutes with \(H^q(G,-)\).
The natural isomorphism
`Langlands.Cohomology.groupCohomologyRestrictScalarsIso` uses the
identity on the functions \(G^i \to B\) that underlie the inhomogeneous
cochains. The differential is compatible with this identification
because the field map preserves the signs in its alternating sum.
Exactness of restriction of scalars gives the isomorphism on homology.

A \(K[G]\)-map \(A \to \operatorname{Res}_{L/K} B\) induces the
\(L\)-linear map \(L \otimes_K H^q(G,A) \to H^q(G,B)\)
`Langlands.Cohomology.groupCohomologyScalarComparison`. It sends
\(\lambda \otimes x\) to \(\lambda\) times the image of \(x\) under the
induced map on \(K\)-cohomology followed by the restriction isomorphism.
The pure tensor formula and naturality of the restriction isomorphism
give compatibility with commuting squares of coefficient maps.
