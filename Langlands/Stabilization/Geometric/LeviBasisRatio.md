# Comparing the product measure to an orbital basis element

The products of local epsilon values in Arthur, *A stable trace formula III*, §3, pp. 39–40, involve choices of local lifts and measures. We use the convention of `DistributionBasis.OrbitalRatio` in `OrbitalLift`. If \(m\) has ratio \(a\) at a lift of \(c\), its raw integral on every geometric test is \(a\) times the invariant basis value at \(c\).

`DistributionBasis.HasOrbitalIntegral B c` asks that the orbital vector of \(B\) at \(c\) be so represented for one lift, one quotient measure and one nonzero scalar. This hypothesis concerns the mathematical choice of orbital basis. A support condition alone would not identify a distribution with the integral.

* `OrbitalRatio.conjugate` transports the measure to a conjugate lift. Invariance of the orbit as a set follows from membership of the new lift. The quotient translation preserves convergence and the value of the integral.
* `OrbitalRatio.at_lift` uses this conjugation and then central translation. The new measure has ratio \(\zeta(z)^{-1}a\), with the inverse dictated by the equivariance of tests.
* `HasOrbitalIntegral.existsUnique` uses the description of the class as a central translate of a conjugacy orbit. The preceding transport gives a ratio at the specified lift. Proportionality of the invariant measures on its centralizer quotient gives existence for the prescribed measure by `Descent.RepresentativeRatios.rescale`. Uniqueness follows from nonvanishing of the basis functional. `ratio` selects this unique unit.

For `LeviMeasuredPlaces`, take a tuple \(q\) whose lift belongs to the central height domain and whose underlying point belongs to \(c\). `productRatio` takes the ratio for the product quotient measure constructed from the tuple. For an epsilon representative \(f\) whose restriction is a global test, `coordinate` proves

\[
  \operatorname{productRatio}(q)^{-1}\operatorname{regular}(f)(q)
    = I(c,f|_{M_V^Z}).
\]

This follows by cancelling the ratio in the measured integral formula. `coordinate_eq` compares two such tuples in the same class with possibly different functions agreeing on the height domain. Both sides are the value of the same linear form on the same restricted test. No factorization of the chosen global basis normalization into local scalars is required.
