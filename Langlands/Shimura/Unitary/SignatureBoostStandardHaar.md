# Haar measure for the standard signature form in boost coordinates

`signatureBoostStandardHaarMeasure` pushes the product of a rectangular
measure and a measure on the two ordinary unitary groups through
`signatureBoostStandardTrivialization`. For additive Haar in the
rectangular factor and Haar in the compact factor, this is a left Haar
measure on `signatureUnitary n r`.

The standard chart is the composition of the split boost chart and
the isomorphism of topological groups `signatureSplitUnitaryEquiv`.
The split Haar result therefore transfers by pushforward. Haar
uniqueness gives the positive scalar comparison, and Fubini gives
the iterated integration formulas. The nonnegative formula takes a measurable
integrand and an s-finite compact factor. The Bochner formula takes an integrable
integrand and s-finite measures on both factors.
