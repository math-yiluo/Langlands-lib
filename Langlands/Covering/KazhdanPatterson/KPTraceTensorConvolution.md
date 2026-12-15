# From local convolutions to adelic tensors

`kpTraceLocalConvolution` means that at each place convolution of the first
two factors gives a nonzero scalar times the third. The scalars can vary
with the place.

For three families of tensor pairs with the same coefficient character,
`kpTraceTensorFactors.coverConvolution` and `linearConvolution` express
the corresponding third global test as a scalar multiple of the convolution
of the first two, assuming the respective local convolution conditions.
The measures are two-sided Haar globally and inversion-invariant Haar
locally, with the stated Borel and sigma-finiteness assumptions. These
are identities before integration along the split centre.

Both proofs use `kpTraceRestrictedFactors.convolution` with the identity
from `kpTraceTensorFactors.squareTail`. The restricted product conditions
follow from `kpTraceProjectedProduct.global`, using properness of the
projection through the finite kernel for the cover and the adelic linear
homeomorphism on the ordinary group. `kpTraceTensorFactors.hasCoverFactor`
also records how `hasCoverFactor_of_finprod` recovers the designated
finite factor of the covering test.
