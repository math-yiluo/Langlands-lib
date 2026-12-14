# The stabilized adjacent coefficient and rational reflection

Let the smaller rank be \(r=m+1\). `adjacentJacquetUnitTest` is the characteristic function of the level-zero lattice in the rectangular source radical, divided by its Haar mass. When the character has conductor zero, the phase is trivial on the lattice. Hence `adjacentJacquetUnitTest_integral` gives a phased integral of one. A compact open truncation can simultaneously contain the lattice and the stabilization threshold while respecting the prescribed Levi action. The source integral on the corresponding open-cell seed is therefore \(\ell_1(v_1)\ell_2(v_2)\).

For the same scalar additive Haar measure in all three rectangular measures, `adjacentStableCoefficient_reflection` proves
\[
 \omega_1(-1)^{r+1}\kappa C(X)\,\Gamma(q^{-1}/X)=1.
\]
Here \(C\) is the Levi-stabilized local coefficient, \(\Gamma\) satisfies `HasAdjacentExchangeGamma`, and \(\kappa\) comes from `AdjacentNormalization`. The hypotheses include row self-duality, the normalized pairing for the irreducible admissible supercuspidal first block, a compact scalar cover for the chosen coefficient of the smooth second block, and nonzero values of both Whittaker forms on the chosen vectors.

First `adjacentStableCoefficient_mul_gamma` applies `adjacentSwappedJacquet_eq_gamma` and the local coefficient equation to the same seed. Cancelling the nonzero product of Whittaker values gives the pointwise identity. The spectral points of a right real ray form an infinite set. Discarding the finitely many denominator roots of the reflected rational function leaves infinitely many evaluations where reflection and its inverse are regular. Their equality proves the rational identity.
