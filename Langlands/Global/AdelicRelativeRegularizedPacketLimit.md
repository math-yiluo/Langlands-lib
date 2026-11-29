# Vanishing of tested regularized pairings for relative Eisenstein packets

`relativeRegularizedPacketLimit` proves `RelativeRegularizedPacketLimitStatement`.
Fix a standard parabolic, one square-integrable inducing form, an Eisenstein
continuation holomorphic on the imaginary axis, and real coordinates on the
space of relative spectral parameters. Let \(v\) be a nonzero vector in the
relative coroot span with strictly positive simple-root evaluations. Along
\(T=k v\), for every smooth compactly supported relative coefficient the
regularized pairing at the identity central translate is eventually integrable
against the test and its tested integral tends to zero.

The inputs include meromorphic continuation, weighted wave-packet decay, and
orthogonality of the tested logarithmically square-integrable form to the
single-form packets of the standard family. The characteristic region uses
fixed Siegel factors with rational covering and exhaustion of the norm-one
rational quotient. The regularized function is assumed holomorphic on an open
neighborhood of the imaginary axis for regular truncation parameters. The
exponential comparison with the characteristic pairing is assumed uniformly
on bounded sets of full imaginary parameters with the stated root margin.
At the identity central translate the logarithm is zero, so the central growth
factor is bounded by two, including for a zero power.

The proof reindexes the finite coordinate type by \(\mathrm{Fin}(n)\).
Coordinate reindexing preserves product Lebesgue measure, and the two spectral
measures have the same normalization \((2\pi)^{-n}\). With this change of
variables `relativeWavePacketSingleFormTest` gives an integrable norm-one
pairing with integral zero. The full-axis continuation is jointly continuous
in the real parameter and adelic argument by
`continuous_eisensteinContinuation_imaginary`, using the positive-dimensional
matrix representation and the meromorphic continuation input. Rational
invariance follows from `eisensteinContinuation_leftRationalInvariant`.
The map from the relative coordinates to the full coordinates is the
subspace inclusion followed by the inverse full chart. Applying
`characteristicSpectralTestLimit` along this map gives the limit equal to the
norm-one integral, hence zero.

This combines the product-coefficient Fourier inversion preceding Lemma 7.11
with the opening of its proof in Patrick Delorme, *On the spectral theorem of
Langlands*, Advances in Mathematics 426 (2023), 109107, p. 35. The comparison
hypothesis is the estimate at the trivial central translate from Theorem 7.1,
pp. 25–26. The published PDF in `delorme-2023-spectral-theorem-langlands` has
SHA-256 `9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
