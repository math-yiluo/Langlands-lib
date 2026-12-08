# The half-modulus on an adjacent pair of Levi blocks

Let \(B\) be an ordered block shape with block sizes \(n_i\). For a Levi point
\(m\), let \(d_i=|\det m_i|_{\mathbb A_F}\). The pairwise formula
`AdelicBlockDeterminantCharacter.leviCharacter_apply` gives
\[
\delta_B(m)=\prod_{i<k}\frac{d_i^{n_k}}{d_k^{n_i}}.
\]
Collecting the logarithms by block gives \(d_i\) the exponent
\(\sum_{k>i}n_k-\sum_{k<i}n_k\).

Let \(R\) consist of the adjacent blocks \(j,j+1\) and insert a Levi point
\(z=(z_0,z_1)\) of \(R\) into \(B\) by `adjacentSwapLeviPair`. All the other
blocks are identity matrices. The two retained exponents each differ from the
corresponding exponent in \(R\) by
\[
c=\sum_{k>j+1} n_k-\sum_{k<j} n_k.
\]
This is `adjacentSwapOuterModulusExponent`. The determinant norm of the
block-diagonal embedding \(\iota_R(z)\) is the product of the two retained
determinant norms. Hence
\[
\delta_B(\operatorname{adjacentSwapLeviPair}(z))
  =\delta_R(z)|\det\iota_R(z)|_{\mathbb A_F}^{c}.
\]

`adjacentSwapRestrictionExponent` is \(-c/2\).
`inv_leviHalfCharacter_mul_adjacentSwapRestrictionExponent` gives the
corresponding identity over \(\mathbb C\). Multiplying the inverse half-modulus
of \(R\) by the determinant twist \(|\det\iota_R(z)|_{\mathbb A_F}^{-c/2}\)
gives the ambient inverse half-modulus at the inserted point.
The proof expands the logarithm of the pairwise product, removes the identity
blocks, and uses the block-diagonal determinant formula. It then writes the
positive square roots and the norm power as exponentials.
