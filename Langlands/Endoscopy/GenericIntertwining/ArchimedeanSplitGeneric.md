# The generic Jacquet cell of a minimal split chart

The split calculation of AGIKMS v3, §2.6, pp. 52–53 uses the pinned Jacquet integral of §1.7, pp. 24–25. This module verifies the `GenericCell` hypotheses of `ArchimedeanCuspidalStatement` for the cell of a `SplitRadical` with minimal parabolic $P$ and the indicated pinned lift $w$ from $P$ to itself.

The unique positive root of `ArchimedeanSplitRoots` is carried to its negative by `SplitRadical.opposite` and uniqueness. The root space transport in `ArchimedeanSplitOpposition` therefore gives
$$
  \operatorname{Ad}(w^{-1})\mathfrak n=\overline{\mathfrak n}.
$$
Using the surjectivity of the exponential chart for each nilradical and conjugation of exponentials, `conjugate_mem` identifies the subgroup conjugated by $w$ into $N$ with the nilradical of the opposite pair. `oppositeEquiv` gives the continuous group isomorphism.

Take the opposite pair itself as the minimal parabolic before conjugation. The rank one Weyl matrix is unitary, so its image is compact in the sense of membership in the specified maximal compact subgroup. `genericCell` uses the isomorphism to lift a point on which the transported additive character is nontrivial. A logarithm in the opposite nilradical belongs to the required simple root space because that space is the whole opposite nilradical. This proves genericity for every nontrivial unitary additive character and every choice of additive Haar measure. The existence of the Jacquet continuation is a separate analytic assertion.
