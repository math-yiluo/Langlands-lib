# Rank-one densities on affine lines

In a factorization of the unnormalized integrals of AGIKMS, Appendix A.6, p. 151, individual roots can see nonzero constant terms in the inducing exponents. This internal calculation allows an arbitrary complex shift in the split real and complex rank-one formulas.

Fix a nonzero complex number $a$ and any complex $s$. The equivalence `Wall.shift` sends $z$ to $g(z)=az+s$. Both it and its inverse are entire. Assume an identity representative, opposite measured charts with directions $H$ and $-w^{-1}H$ (using the inverse split map), a unitary admissible inducing representation, and admissibility of the two parameter curves for their respective continuations. Write $p$ for the forward curve. The reverse operator is evaluated on its Weyl transport and returned to the original induction.

* `RealKernel.CotangentChart.shifted` assumes half-turn parity $e$ and $p(z)(H)=g(z)$. Its density is `realPair e` at $g(z)$.
* `ComplexKernel.PlanarChart.shifted` assumes circle weight $m$ and $p(z)(H)/2=g(z)$. Its density is `inducedPair` of index $|m|$ at $g(z)$.

In both cases `DensityPair` gives the compact-finite curve tests in arbitrary fixed pictures and both compositions equal to the reciprocal density times the identity on smooth sections in punctured neighborhoods of every parameter. This makes no assertion about a value at the center.

The proof applies `commonLine_reindex` with $g^{-1}$, using $H/2$ for the complex coordinate. On this common line the single grade-one character with zero radial exponent and the indicated parity or weight gives the required density by `signSpectrum_density` or `angularSpectrum_density`. The corresponding chart theorem `lineTests` now applies with the identity scalar parameter. Finally `LineTests.densityPair` pulls the result back along $g$, and the same single-character formula identifies the shifted density. Admissibility of the original curves remains an input.
