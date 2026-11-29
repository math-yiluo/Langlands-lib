# Padded determinant pullbacks

Separate the last exponent from the tuple of powers appended to the original general linear matrix. The partial matrix is invertible with determinant equal to the original determinant to the power one plus the sum of the retained exponents. If the complete tuple sums to minus one, the inverse determinant of the partial matrix equals the last appended power. This identifies the full padded special-linear embedding with the ordinary determinant embedding applied to the partial matrix.

The partial matrix is also the product of the original block and the block diagonal matrix of the retained powers, each inserted with identity on the other block. The two factorizations identify the padded cocycle pullback with evaluation on the two partial general linear matrices.

This implements the padding construction of Kazhdan and Patterson, *Metaplectic forms*, §0.1, printed p. 43 (PDF p. 10). [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
