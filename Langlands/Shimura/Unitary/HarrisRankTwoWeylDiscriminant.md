# The Weyl discriminant in rank-two Harris matrix coordinates

The ordinary Weyl discriminant in Henniart–Lemaire, II.2.10, is defined in
`WeylIntegrationData` as the coefficient of degree two in the characteristic polynomial
of \(\operatorname{Ad}(g)-1\) when \(g\) has size two. In this size the coefficient is
the sum of the six principal minors of order two. The proof uses the standard matrix
units to compute those minors and the adjugate formula to simplify their sum to
\(4-(\operatorname{tr}g)^2/\det g\). This argument applies over every field and includes
matrices with repeated eigenvalues.

The boost matrix of `HarrisBallCartan` has diagonal entries \(\cosh t\) and
off-diagonal entries \(\sinh t\) in size two. Multiplying it on the right by
the compact diagonal phases \(z_0,z_1\) gives the matrix \(x\) in
`HarrisRankTwoWeylDiscriminantStatement`. The coordinate swap on the left gives
the matrix \(y\). With \(V=|z_0+z_1|^2\), the identity
\((z_0+z_1)^2/(z_0z_1)=V\) and the trace and determinant formulas give
\(\lvert D(x)\rvert=|4-\cosh^2(t)V|\) and
\(\lvert D(y)\rvert=4+\sinh^2(t)V\).
The bound \(V\le 4\) and \(\cosh^2t-\sinh^2t=1\) compare these absolute values.
The swap preserves the squared Hilbert–Schmidt height by permuting the two rows.
