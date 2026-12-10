# Entire normalization of the complex determinant distribution

For a Schwartz function \(\Phi\) on \(n\times n\) complex matrices,
`complexDeterminantKernel` is the product of \(\Phi(X)\) and
\((\det X/|\det X|)^m |\det X|^{2z}\) on the invertible locus, with value
zero on singular matrices. `ComplexDeterminantContinuationStatement` gives
an entire continuation of its additive Haar integral multiplied by
\(\prod_{j=1}^n \Gamma_{\mathbb C}(z+j+|m|/2)^{-1}\), with agreement for
\(\Re z>0\). This is the complex determinant distribution used in
Olshanskii, *Intertwining operators for representations induced from
parabolic subgroups*, Lemma 1.2(a), in the normalization of absolute
values in `ComplexTateProduct`.

The proof realizes the angular determinant character as a vector in the
complex principal series with weights \(m\) and exponents
\(j-(n-1)/2\) for \(0\le j<n\). The Borel half-modulus cancels the real
power of each diagonal entry. At the square-zeta parameter
\(z+(n+1)/2\), the determinant power in the Haar integral is \(z+n\),
and the matrix Haar density subtracts \(n\), recovering the additive
integral. The principal-series exponents shift the Gamma arguments by
\(1,\ldots,n\). `complexSquareZetaNormalization` constructs the
continuation using the entire product Tate normalization.
