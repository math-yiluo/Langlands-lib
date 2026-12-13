# Real twists of the character identity

`IsKPCharacterLift.realTwist` is a consequence of the character identity defining `IsKPCharacterLift` (Zou 2023, equation (3.2)). A determinant twist of real exponent $s$ on the cover corresponds to exponent $ns$ on the linear group.

Indeed, the projection of the corrected star lift of $x$ is $x^n$. For every $t^n=x^n$, the factor at the star lift is therefore $|\det(t)|^{ns}$. `HasCharacterValue.twist` multiplies each local character value by this common factor. The proof distributes the factor through the outer `finsum` and rewrites the sum over the equality proof as an if-expression. The discriminants, normalizing constant and coefficient ratios are unchanged. The twists have open kernels and preserve irreducibility and admissibility. The cover twist is trivial on the coefficient subgroup.

The same power calculation on scalars is recorded separately for central characters. `kpNormalizedProductTwistEquiv` uses `normalizedProductDeterminantTwistEquiv` with the smooth real power of the field norm, to twist a normalized product by twisting all its factors.
