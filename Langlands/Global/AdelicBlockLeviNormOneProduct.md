# Norm-one quotients of block Levi groups

Let \(F\) be a number field and \(M\) the standard Levi subgroup of
\(\mathrm{GL}_n\) for a block shape with sizes \(n_i\).
`blockLeviNormOneEquiv` identifies \(M(\mathbb A_F)^1\) with
\(\prod_i \mathrm{GL}_{n_i}(\mathbb A_F)^1\) as topological groups.
`blockLeviNormOneEquiv_rational` identifies the principal subgroup with the
product of the principal subgroups.

`BlockLeviNormOneProductMeasureStatement` says that the pushforward of the
chosen quotient Haar measure on \(M(F)\backslash M(\mathbb A_F)^1\) by
`blockLeviNormOneQuotientEquiv` is a positive finite multiple of the product
of the chosen quotient Haar measures on the norm-one block quotients.
`blockLeviNormOneProductMeasure` proves the statement.

The coordinate maps come from the standard Levi's block projections.
The map from the full adelic Levi to its matrix blocks is a homeomorphism
because the Levi embedding in the ambient adelic group is a closed embedding.
The norm-one condition is equivalent to determinant norm one in each block
by the block character computation in
`Langlands.Global.GeneralLinearStandardFamilyBlockHeights`.
This condition lets the inverse assemble a tuple of norm-one blocks into
a norm-one Levi point. Naturality carries rational points to their rational
block projections. Conversely, the rational block diagonal matrix gives a
rational point of the Levi with those projections.

Uniqueness of Haar measure compares the transported group Haar measure with
the product of the block Haar measures. The proof transports the
fundamental-domain quotient measure using
`Langlands.Global.DiscreteLeftCosetMeasureTransport`, then applies
`Langlands.Global.FiniteProductLeftCosetMeasure` to pass to the product of
the block quotients.
