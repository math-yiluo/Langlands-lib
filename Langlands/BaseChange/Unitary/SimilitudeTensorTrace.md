# Scalar Fourier coefficients of adelic tensor traces

Fix a chart compatible with a finite level, a trace normalization and a bounded operator $J$ on the positive-centre quotient Hilbert space. `SimilitudeArchimedeanChart.scalarFamily` constructs a `ScalarTraceFamily` from the integrated action of tensors with variable scalar test, a fixed compact projector and a fixed left level-invariant finite test, precomposed by $J$.

The scalar action uses right translation by the infinite adelic point with coordinates $(x,1)$. Left invariance of adelic Haar identifies translation of the integrated operator with replacing $h(s)$ by $h(x^{-1}s)$. Applying `exists_similitudeTensorMatrixWeight` to this replacement and changing variables for scalar Haar gives the required translated matrix weights.

For a tensor test $f$ whose infinite factor is $h$ times the chosen compact projector, `exists_traceCoefficients` produces a continuous function on the chart's scalar torus with value $\operatorname{tr}(R(f)J)$ at one. Its coefficient against $\overline\chi$ is

$$
\left(\int h(s)\chi(\mathrm{torus}(s))\,ds\right)\operatorname{tr}(R(u)J)
$$

for every projected tensor test $u$ at $\chi$ with the same compact types and finite factors. The proof uses the common finite Schwartz tensor from the construction of `SimilitudeTensorTest.exists_finiteFactor`. Both operators are trace class by the finite convolution decomposition and the ideal property. The formula follows from `ScalarTraceFamily.coefficient` and the defining scalar pushforward of a projected test. This gives a common computation for ordinary and twisted traces.
