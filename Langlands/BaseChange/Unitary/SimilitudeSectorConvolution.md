# Convolution of real compact sectors

Probability Haar on the compact product is the product of the probability
Haar measures of its factors. Fubini computes convolution of sector kernels
as the product of the factor convolutions. Each factor is idempotent by
`compactCharacterProjectorConvolution`. If two sector kernels differ, a
factor kernel differs. Equivalence of the two representations at that
factor would preserve their dimensions and traces, so its convolution is
zero by compact character orthogonality.

The map that regroups the upper compact coordinates by cyclic index is a
continuous group isomorphism. It preserves probability Haar. In these
coordinates the repeated sector kernel is a product of copies of the
base kernel, and `similitudeArchCompactNorm` is the ordered product.
`integral_cyclicProduct_idempotent` gives the asserted equality against
continuous weights.
