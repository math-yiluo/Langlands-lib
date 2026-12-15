# Trace class from local convolution and a supercuspidal factor

`kpTraceSupercuspTensor` asks for three tensor pairs with the same
coefficient character. The covering factors of the first two convolve
locally to nonzero scalar multiples of the third. Both input restricted
tensors must be smooth adelic cover tests. The second has a local factor
obtained by pulling back a supercusp form through the designated local
cover isomorphism.

`kpTraceSupercuspTensor.traceClass` treats a central test whose underlying
function is the normalized split average of this third tensor. Under the
stated Haar, quotient, topology, and compatibility assumptions, any operator
realizing the cutoff test is trace class, has image in the discrete part,
and gives `kpTraceOperatorTrace` with its operator trace.

The proof uses unimodularity of the linear adelic group and the finite
central covering to obtain a two-sided Haar measure on the cover.
`kpTraceTensorFactors.coverConvolution` and `hasCoverFactor` then place the
normalized restricted tensor in the span of convolutions with a supercusp
factor on the right. The split average identity `kpTraceCoverSplit_average`
allows `kpTraceIsSplitAverage.supercuspProduct` to be applied directly.
This criterion assumes the smooth convolution inputs and does not construct
them from matching conditions.
