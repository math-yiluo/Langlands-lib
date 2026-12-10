# Special unitary directions of the local similitude exponential chart

Let \(B\) be a finite-dimensional simple rational algebra with a second-kind
involution \(\sigma\). Over a complete ultrametric extension field \(R\) of
\(\mathbf Q\), use the left regular norm on \(R\otimes_{\mathbf Q}B\) and
assume that some nonzero natural number has norm less than one in \(R\).
The small similitude exponential belongs to the kernel of the norm-multiplier
map exactly when its direction lies in the scalar extension of the rational
special unitary Lie space. For a hermitian twist, the same criterion uses the
twisted Lie space and the original fixed field of the center.

The multiplier criterion uses continuity of the involution to pass it through
the exponential series. A similitude Lie direction \(X\) satisfies that
\(X+\sigma(X)\) is scalar, so \(X\) and \(\sigma(X)\) commute. The defining
similitude equation then compares the multiplier with
\(\exp(X+\sigma(X))\). Injectivity of the exponential near zero identifies
multiplier one with \(X+\sigma(X)=0\).

The rational special unitary Lie space is the kernel of the pair consisting
of \(X\mapsto X+\sigma(X)\) and the reduced trace. Flat scalar extension
preserves this kernel. `restrictedTraceCenterTensorEquiv` identifies the
scalar extension of the rational center with the coefficient algebra of the
restricted norm by tensor cancellation. Distributing the tensor product over
the pair then identifies the extended kernel with the skew equation and the
vanishing of the restricted reduced trace.
`SimilitudeLocalNormExponential` identifies this second equation with
the reduced-norm coordinate being one. The two coordinate tests give the
results `eventually_rationalNormMultiplierMap_exp_mem_ker_iff` and
`eventually_rationalTwistNormMultiplierMap_exp_mem_ker_iff`.
