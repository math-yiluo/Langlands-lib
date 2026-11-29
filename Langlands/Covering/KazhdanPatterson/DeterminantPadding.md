# Padded determinant embeddings and their twisting exponents

Kazhdan and Patterson, *Metaplectic forms*, §0.1, printed p. 43
(PDF p. 10), send a matrix \(g\) to the block diagonal special linear
matrix with blocks \(g\) and the powers \((\det g)^{t_i}\), where
\(\sum_i t_i=-1\). They use the embedding to normalize the integral
splitting by pullback from the special linear group. The parameter
\(c=-1+\sum_{i<j}t_i t_j\) belongs to \(\mathbb Z/n\mathbb Z\), as
specified on printed p. 41 (PDF p. 8).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

`determinantPaddingEmbedding` constructs the actual homomorphism for a
commutative ring. Its determinant is the product of the leading
matrix's determinant and the appended determinant powers. The leading
block recovers the input, giving injectivity. Each entry is a continuous
function of the matrix over a topological ring. If a matrix and its
inverse have entries in a subring, their determinants lie in the
subring by the determinant expansion. The determinant is then a unit
of the subring, so all appended powers are integral as well.

The same block matrix defines `partialDeterminantPadding` with any
retained tuple of exponents, viewed in the general linear group. Its
determinant is the original determinant raised to one plus the sum of
that tuple.

`exists_paddingExponent_modEq` proves the arithmetic assertion about
\(c\). Start with the single exponent \(-1\). Appending \(1,-1\)
preserves the sum and subtracts one from the pairwise sum. The resulting
integers \(-1,-2,\ldots\) represent every residue class for \(n>0\).
The module constructs the embedding and its parameter. Comparison of
coverings along this embedding requires the cocycle restriction formula.
