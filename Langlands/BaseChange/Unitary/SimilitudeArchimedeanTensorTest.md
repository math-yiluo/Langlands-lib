# Real and finite factors of tensor tests

`similitudeChartTensor` pulls the product of a compactly supported
scalar test and a compact character projector back through the
archimedean coordinates. Compact support follows from the compactness
of the unitary factors. The weighted integral formula transports Haar
measure by the chart and applies Fubini.

The convolution formula transports the integral by the same chart.
The product integral is the scalar convolution times the convolution
of the two projector kernels. Compact character idempotence gives
the same projector for a self-convolution, and compact character
orthogonality gives zero for different projector kernels.
`SimilitudeTensorTest.withArchSelfConvolution` uses
this form of the real factor and retains the original finite tuple.
The finite Schwartz–Bruhat tensor uses the retained functions and the
open level condition away from their places.
