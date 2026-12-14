# Absolute bounds for periodized level kernels

`HasKernelBound` asks for integrable majorants of a real function times the absolute values of a family of complex weights, with a finite limit for the integrals of the majorants. The property passes to smaller functions and to finite sums by monotonicity and linearity.

For the frame level map, `frameKernelWeight` evaluates the periodization of a kernel on the row of level coordinates. Its product with any integrable test is integrable since the periodization descends to a continuous function on the compact row quotient.

`absLevelKernel` takes the complex embedding of the pointwise norm. The normalization of the original kernels includes unit integral of the norm, so this operation preserves `IsLevelApproximation`. Absolute convergence and the triangle inequality bound the absolute value of each periodization by the periodization of this new kernel, which is real.

For the division algebra hypotheses of `tendsto_frameKernelIntegral`, consider a continuous test with nonnegative real part such that the test and its continuous Fourier transform are both dominated by Schwartz functions on finite adelic boxes. The real part of its product with the new weight majorizes its real part times the absolute value of the original weight. The integrals converge to the real part of the phase series by the level approximation theorem. This gives `hasKernelBound_frameKernelWeight`.
