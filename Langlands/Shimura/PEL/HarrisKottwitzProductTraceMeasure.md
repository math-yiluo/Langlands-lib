# Product Haar normalization of the Harris geometric expansion

The theorem `exists_normOneQuotientPointsProductHaar` constructs the Haar
measure on the finite adelic group giving a given compact open subgroup
volume one. Its product with a prescribed real norm-one Haar measure, in
the quotient coordinates, satisfies `IsProductHaar`. The measure is a
nonzero scalar multiple of `normOneQuotientPointsHaar` by Haar uniqueness.
Right invariance follows from that of the canonical quotient Haar measure.
The rectangle identity follows from the product measure formula and the
finite level normalization.

The norm-one adelic group is second countable. The product chart and the
embedding \(g_f\mapsto(1,g_f)\) give second countability of the finite factor.

The construction `GeometricSide.rescaleAmbient` multiplies each orbital
quotient measure by the ambient scaling factor. The centralizer Haar
measures and the rational centralizer quotient measures have the same
normalization. Quotient integration preserves compatibility under this
scaling, and `GeometricSide.rescaleAmbient_value` gives the corresponding
scaling of the finite orbital sum.

These are consequences of Haar uniqueness and quotient integration for
the product measure used in Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties* (1992), §4.
