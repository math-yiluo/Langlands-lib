# Proof of the unitary polarization

`unitaryProjection` proves `UnitaryProjectionStatement`.

`UnitaryProjection.mem` describes the Lie algebra by the signed adjoint.
Write \(J\) for the signed antidiagonal, \(M\) for the conjugate transpose
of \(X\), and \(S\) for the signed adjoint. Since \(J^2\) is scalar and
\(JJ^t=1\), one has \(JS(X)=MJ\). Multiplying the Lie equation
\(MJ+JX=0\) by \(J^t\) on the left gives \(S(X)=-X\), and multiplication
by \(J\) gives the converse. The proof also checks entry by entry that
`opposite` equals `oppositeUnitShift`, separating off the first row
and last column.

Use `signedShift` for the skewness and powers of the shift and the
commutation of the strict upper projection with \(S\). The product
reversal in `signedTrace` implies bracket closure. Restrict the bracket
as a bilinear map and the projection as an endomorphism. The trace
identity in `signedTrace` gives the formula for \(\beta(dm,y)\), and
skewness follows by interchanging the bracket arguments.

Apply the field trace and the factor \(c/2\) to the adjacent-entry and
complementary projection identities of `signedShift`. Its centralizer
and trace vanishing assertions give the two kernel conditions.
