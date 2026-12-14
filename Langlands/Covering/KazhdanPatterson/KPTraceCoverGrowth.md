# Growth of smooth convolutions on quotients of central covers

`quotientCoverSmoothing` convolves the pullback of a quotient $L^2$
vector with a test function, using the covering Haar measure.
`quotientCoverSmoothing_growth` derives a height bound with a single
exponent for all test functions and vectors from `kpTraceMassBound` and
a height bounded below by one. The argument requires compatible measures
on the group, the closed subgroup and its left quotient, with the indicated
invariance and finiteness hypotheses.

This adapts the argument of `groupSchemePositiveQuotientL2Smoothing`.
First apply `quotientConvolutionKernel` to a compactly supported continuous
cutoff equal to one on a given compact set. Integrability at the identity
proves local integrability of the pulled back vector. For the actual test
function the kernel theorem represents evaluation by an inner product.
Cauchy–Schwarz bounds the value by the vector norm times the kernel norm.
The square of the latter is controlled by a constant times the subgroup
mass of the conjugate of the support times its inverse. Since the height
is at least one, the original mass exponent suffices after taking square roots.

`hasSmoothCuspidalImage_convolution` assumes every output is an integrated
right action on a quotient vector whose pointwise convolution is cuspidal.
`integratedTranslationPointwise` identifies the descended convolution with
the output almost everywhere. `coverRightConvolutionDifferentiation` gives
smoothness and passes each derivative to the test kernel. By
`coverConvolutionKernelDerivative_testFunction` the resulting kernel is
again a test function, so the common exponent applies to every derivative.
