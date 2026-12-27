# Testing proper induction on projected convolutions

The distributional comparison of Arthur, *A stable trace formula I*,
§10, pp. 144–146, Proposition 10.7, uses the ordinary spectral terms
of §3, pp. 45–46, (3.11)–(3.12). This module gives a derived criterion
for recovering continuous weights on the proper inducing axes from
a restricted set of ordinary tests. Central projection and extension
by the outside unit follow §§1–3, pp. 13–15, 24–26 and 38–39.

## The test family

Work at the ambient level of a `UnitaryExpansion` and fix a family of
`LevelKernel` data. In particular the domain Haar measure is invariant
under inversion, each $A_{\pi,i}=\pi(k_i)$ has finite rank, and the
projected products have norm-one Hecke lifts after extension outside.
The tests in `tested_iff` are the central projections of
$$
  (k_i\ast b)\ast k_i^*,\qquad b\in C_c(L.\mathrm{Domain},\mathbb C).
$$
Here convolution uses the given domain measure, $k_i^*$ is conjugate
inversion, and projection uses the given central measure and character.

`KernelCover` requires that some $A_{\pi,i}$ be nonzero at each
regular proper label. For each $i$ its rank must be essentially bounded
for the proper measure, with a bound allowed to depend on $i$.
The transforms of the displayed tests must be measurable and their
induced values continuous along every proper axis.

## From restricted tests to all tests

Assume the ambient label space is standard Borel. Let $A$ be a
`ContinuousInduction` with `Regular` on every proper axis. Assume
also continuity of each ordinary outside weight on its proper axis.
`KernelCover.tested_iff` proves that absolute convergence in the
sense of `AbsoluteBranches` and equality of the branch sum with
`E.induced` on every displayed test are together equivalent to
pointwise equality of all proper inducing weights with the ordinary
ones. `KernelCover.recover` gives absolute convergence and the
distribution identity for every level test, together with
`A.proper = E.difference` at all labels.

Indeed `LevelKernel` gives surjectivity and distinct kernels on the
positive-dimensional parts. Each nonzero outer action has a range of
positive dimension. Every test in the compression space has the same
level operators as one of the displayed tests. The operator trace
formula gives equality of transforms. This transports measurability,
continuity, absolute convergence and the tested identities to the
compression spaces, since the branch terms use just the transform
and the ordinary induced term integrates it against the ordinary
coefficient. Apply `MatrixIdentification.tested_iff`. Conversely,
equality of weights implies absolute convergence and equality of the
integrals on the entire level space. The pointwise proper transpose
follows by `proper_of_weights`.

The criterion assumes the cover, the analytic conditions and the given
ordinary expansion. It does not identify endoscopic transfer with the
tested branch sums or establish the required lift and rank bounds.
