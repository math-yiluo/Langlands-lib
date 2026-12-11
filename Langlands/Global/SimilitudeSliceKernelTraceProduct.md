# Product measures on the norm-multiplier slice kernels

The original and hermitian-twisted slice kernels are products of a real
coefficient kernel and a finite adelic coefficient kernel. The definitions
`rationalNormMultiplierSliceKernelTraceProduct` and
`rationalTwistNormMultiplierSliceKernelTraceProduct` transport the real
special unitary trace Haar of `SimilitudeRealKernelDensity` to the real
coefficient kernel and take its product with a given finite kernel measure.

The two right coset fiber formulas apply to a split real exponential box
times a finite adelic set. They assume that the given right-invariant
slice kernel measure becomes a scalar multiple of the reference product
in the coordinates of `SimilitudeSliceNormMultiplierProduct`. The
central box must be injective under the real norm-multiplier map, and
the finite kernel measure must be s-finite. The formula applies with
any Borel measurable space on the slice kernel, including the space
induced from the ambient slice in Weil integration.

The real fiber description of `SimilitudeRealSliceTraceFibers` gives an
element \(j\) in the real coefficient kernel. Right translation by the
slice kernel element with coordinates \((j,1)\) identifies the fiber
with the inverse image of the product of the special unitary
exponential box in real kernel coordinates and the finite right coset
fiber. Right invariance removes this translation from the mass, and
`Measure.prod_prod` gives the product of the two masses, multiplied by
the given scalar.
