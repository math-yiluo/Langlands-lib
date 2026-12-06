# Local smooth tests on the Harris norm-one group

Write \(G_1=\{g:|\nu(g)|=1\}\) and let \(p\) send a point of \(G_1\) to its
tuple of matrices at the real places. A smooth compactly supported real
function \(\beta\) on the space of matrix tuples gives a Harris test whose
restriction to \(G_1\) is \(\beta\circ p\), viewed as complex-valued. The
extension has the specified continuous split-centre covariance.

`isClosedEmbedding_pointMatrices_normOne` identifies \(p\) as a closed embedding.
On the norm-one group the signature adjoint and the multiplier recover the inverse
continuously from the matrix tuple. In real algebra coordinates the pullback of
\(\beta\) is a composite with a real linear map from a finite-dimensional
space, which gives smoothness. The closed embedding preserves compact
support under pullback. `TestFunction.ofNormOne` then supplies the extension.

`eqOn_zero_of_integral_normOneTest_eq_zero` is a local uniqueness criterion.
Let \(\mu\) be finite on compact subsets of \(G_1\) and positive on its
nonempty open sets. If a complex-valued function is continuous on an open
subset \(V\) and pairs to zero against every Harris test supported there on
the slice, it vanishes on \(V\). For \(g_0\in V\), the complement of the image
of \(G_1\setminus V\) is an ambient open neighborhood of \(p(g_0)\).
An ambient smooth cutoff supported there and equal to one at \(p(g_0)\)
makes the localized density globally continuous. The bump separation lemma
in `CompactFiberBumpSeparation` applies to this density, since each tested
product of two ambient bumps again gives a Harris test supported in \(V\).
