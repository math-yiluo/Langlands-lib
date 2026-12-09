# Convolution powers and a spherical weight

`compactlySupportedMulConvolutionPowers` starts at \(f\) at index zero,
then convolves on the left by \(f\) at each step. The function at index
\(m-1\) is the \(m\)-fold convolution \(f^{*m}\).
`HasSphericalProduct` expresses
\(\int_K \phi(xky)\,d\nu(k)=\phi(x)\phi(y)\).
The ambient group is locally compact and second countable with its Borel
σ-algebra. Its measure is left and right invariant, σ-finite and finite on
compact sets. The compact subgroup has its Borel σ-algebra and a probability
measure \(\nu\). For continuous positive \(\phi\) with
\(\phi(x^{-1})=\phi(x)\) and the product identity, the estimates apply to
nonnegative continuous functions \(f\) of compact support which are
bi-invariant under the subgroup.

The ordinary integral of \(f^{*m}\) is \((\int f)^m\). The weighted
integral \(\int f^{*m}\phi\) is \(c^m\) for \(c=\int f\phi\).
Inserting the compact average, using translation invariance and
Fubini, gives \(\int f(y)\phi(y^{-1}x)\,dy=c\phi(x)\) and
\(\int f(y)\phi(yx)\,dy=c\phi(x)\). The latter gives the weighted
integral identity after applying the convolution pairing formula.

The ratio \(f/\phi\) is bounded on the support of \(f\), so
\(f\le C\phi\) globally for a nonnegative constant \(C\).
The first average identity propagates the bound to
\(f^{*m}\le Cc^{m-1}\phi\). Multiplying by \(f^{*m}\) and
using the weighted integral identity gives
\(\int(f^{*m})^2\le Cc^{2m-1}\). These scalar estimates supply
the convolution growth bound in the moment method of Cowling,
Haagerup and Howe, *Almost L² matrix coefficients* (1988),
Theorems 1 and 2.
