# Iwasawa exponents for the product of general linear groups

The upper triangular subgroup `linearBorel` has one diagonal order at each place and matrix position. `GeneralLinear.Iwasawa.exists_mul_upperTriangular` gives an integral right correction in each factor. The orders of the resulting triangular matrix depend only on the coset because a triangular matrix whose entries and inverse are integral has integral unit diagonal entries. The additive law on the upper triangular subgroup gives `linearChartValuation`.

At an unramified prime, each diagonal entry is a power of the rational prime times an integral unit. The proof removes the resulting integral diagonal matrix on the right, and the remaining triangular point factors as the diagonal powers times an upper unipotent point. Conversely, such a representative has the given orders by multiplication of triangular diagonals. Thus `linearIwasawaExponents` satisfies `IsLinearIwasawaExponent` on each coset.

The factorization is the matrix form of Cartier, *Representations of p-adic groups: a survey*, Corvallis I (1979), §3.5, printed p. 140. The orders index the torus quotient of §4.2, printed p. 146.
