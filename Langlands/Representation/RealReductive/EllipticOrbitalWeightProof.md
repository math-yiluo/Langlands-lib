# Conjugation integrals on the elliptic regular set

`Langlands.RealReductive.ellipticOrbitalWeight` applies
`ellipticOrbitalWeightReduction` to the uniform temperedness estimate
`ellipticOrbitalTempered` on the zero group. The resulting exponent works on
the entire elliptic regular set. Only the bound for the integrals depends on
the compact subset of that set.

The key quantifier in the estimate is that the finite list of derivative
seminorms is fixed before the compact subset is chosen. The reduction takes
$r$ to be the sum of the positive parts of their powers. The weight
$w_r=\Xi(1+\sigma)^{-r}$ then admits increasing smooth compactly supported
tests whose supremum dominates it and whose listed seminorms are uniformly
bounded. Monotone convergence gives the compact bounds, including the
singleton bounds needed for integrability.

For a continuous test $f$, the order-zero seminorm at $r+1$ bounds $|f|$ by
a constant times $w_r/(1+\sigma)$. On a compact family of parameters, the
compact-centralizer length estimate forces the conjugates to have uniformly
large length outside a suitable compact set of conjugators. The extra factor
therefore makes the tails uniformly small. The compact truncations are
continuous, which gives continuity on each compact family and hence on the
elliptic regular set. This argument uses no derivatives of $f$.

The historical sources are Harish-Chandra, *Harmonic analysis on real
reductive groups I. The theory of the constant term* (1975), §17, Theorem 1,
printed pp. 145–146, for the Schwartz estimate, and *Discrete series for
semisimple Lie groups II* (1966), Theorem 5 and the support discussion,
printed pp. 32–33, for the weight and support estimates. The statement page
explains the differences in group hypotheses and normalization. The
reduction above derives the continuity assertion under the order-zero
hypotheses directly from the uniform estimate and the length comparison.
