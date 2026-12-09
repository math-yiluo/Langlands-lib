# The trace Casimir on determinant-twisted Jacobi–Trudi functions

The function `twistedJacobiTrudi i α m` multiplies the Jacobi–Trudi function of factor \(i\) by its smooth determinant twist. Applying the Leibniz rule twice to each invariant direction gives the Casimir product rule with twice the weighted pairing of first derivatives.

For a nonnegative weight \(\alpha\), the determinant eigenvalue and the mixed pairing from `SchurMatrix` add \(nm^2+2m\sum_a\alpha_a\) to `weightCasimir α`. Pairing the indices \(a\) and \(n-1-a\) gives \(\sum_a(n-1-2a)=0\), so this is precisely `weightCasimir` at the shifted weight \(\alpha+m\). Each matrix-unit direction is supported in a single factor. The weighted pairing between one factor and a product over other factors therefore vanishes term by term. The product rule then gives the sum of the eigenvalues for any finite product, including the empty product.
