# From dominated central quotient truncations to an elliptic Fourier density

`ellipticFourierWeightedTruncationReduction` reduces
the weighted Fourier density assertion to two estimates on an increasing
compact exhaustion of the central quotient. The truncated averages of
the weighted transformed elliptic test must converge almost everywhere, and on
each compact subset of the algebra their norms must have a single
integrable majorant independent of the truncation.

The joint conjugation kernel times the weight is continuous. Absolute
integrability of each scalar kernel follows from the unweighted
elliptic average since the weight has norm at most one. The truncated averages are
almost everywhere strongly measurable as integrals against finite
restrictions of Haar measure. The almost-everywhere limit is also almost
everywhere strongly measurable, and the compact-set bounds pass to it.
Thus the limit is locally integrable.
For a Schwartz–Bruhat test, Fubini on each truncation is justified by
integrability on the product of the two compact supports. Dominated
convergence on the support of the test identifies the limit of these
integrals with the pairing against the locally integrable limit. On the
central quotient side the integrable scalar kernel converges along the
compact exhaustion by absolute convergence of the elliptic Fourier
average. Uniqueness of limits identifies the two pairings.

This is the limiting step of the proof strategy for Harish-Chandra's
Theorem 1.18 in *Admissible invariant distributions on reductive
p-adic groups* (1999), §1.5, printed p. 12. The group version applies the
same limiting argument in *Harmonic Analysis on Reductive p-adic Groups*
(1970), Part VIII §3, printed pp. 101–103. Convergence of the truncations
and their bounds are the hypotheses of the reduction.
`ellipticFourierTruncationReduction` specializes to the constant weight one
and gives the reduction for `EllipticFourierAveragingStatement`.
