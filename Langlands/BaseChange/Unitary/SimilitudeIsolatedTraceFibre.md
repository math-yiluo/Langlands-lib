# Extracting an isolated regular fibre from the similitude trace identity

Fix a rational regular parameter and a point of its adelic norm fibre.
Suppose all contributing rational terms in both trace expansions lie over
that parameter. Even when the local tests at the prescribed place are free,
the trace identity then fixes the ratio of the two unrestricted adelic
fibre sums to \(1/l\), where \(l\) is the cyclic degree.

The proof uses the geometric weights on the two fibres to rewrite the
finite trace sums. The common rational multiplicity is positive because
the localization kernel is finite and contains its identity. The
centralizer volume is positive and finite. These facts allow the weight
to be cancelled, and the remaining coefficient is the positive-centre
Haar factor \(1/l\). The resulting equality uses the same adelic sums as
the prescribed-place factorization.

This is the cancellation after isolation in Clozel, *The fundamental
lemma for stable base change*, Duke Math. J. 61 (1990), p. 295. The
geometric weights and factorizations used here are those of
`SimilitudeStableBaseChangeGeometricComparison`.

`similitudeTraceFibreWeight` is the complex weight of a fibre with multiplicity $m$ and reference volume $V$.
