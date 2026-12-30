# Proof of principal induction from geometric restriction

`principalGeometricInduction_of_inputs` reduces the
[geometric induction statement](LocalPrincipalGeometricInduction.md) to
the Levi bifactor comparison, orbital descent, the two trace identities
and the induction argument on matching constant terms.

For a fixed source orbit $x$, its existence permits the choice of the
base value in `Row.Factors`. Apply the absolute comparison of
`LeviBifactorStatement` to the graph of the source bijection with scalar
one. This gives equality of the coefficients at $x$ and its image.
Thus `Row.Restricts.lifts` can reindex both components of the ambient
weight pair by the two bijections. It obtains precisely the pair of
lifted weights of the Levi row, which therefore belongs to the span
of the ambient weights. This argument also covers an empty source sum.

`PrincipalData.FactorDescent.rowDescent` performs this comparison at each
stable cut, relevant Weyl label and selected Levi row. The
[chart calculation](LocalPrincipalRoots.md) identifies both positive
roots via Haar characters and supplies `PrincipalData.TraceCharts`.

`principalGeometricInduction` specializes the reduction to the four
proofs. [Bifactor.leviBifactor](../SimultaneousTransfer/LeviBifactorProof.md)
supplies the absolute comparison above. The resulting row descent lets
[principalDescent](LocalPrincipalDescentProof.md) deduce matching of the
normalized constant terms. Using the chart identities,
[principalTrace](LocalPrincipalTraceProof.md) gives the ordinary and
twisted trace formulas. Finally
[principalInduction](LocalPrincipalInductionProof.md) applies both
formulas to these matching constant terms and the given presentation by
ambient rows, which is definitionally `PrincipalData.Presents`.
