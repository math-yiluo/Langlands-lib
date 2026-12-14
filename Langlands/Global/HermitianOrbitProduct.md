# Stabilizer covolumes in Hermitian frame unfolding

`HasFrameOrbitProduct` expresses the hypotheses for integration at one rational
level. A group $K$ with left invariant measure $\kappa$ embeds measurably in
the ambient group. A countable subgroup maps onto the image of the rational
stabilizer and has a fundamental domain $D$ of finite measure. The given real
coefficient is $\kappa(D)$ converted to a real number. `IsOrbitProduct` describes
how to integrate on the ambient group using $\kappa$ and the specified orbital
measure, projecting by evaluation at the rational representative. Both factor
measures are assumed s-finite.

`HasFrameOrbitProduct.measure` applies `existsUnique_frameTransport_map` and
`RankinSelbergGlobal.Unfolding.existsUnique_mem_iUnion_smul` to turn a strict
ambient domain into a strict domain for the rational stabilizer. The translates
form a countable union because the algebra is finite dimensional over the
rationals. `IsOrbitProduct.map_restrict` thus evaluates the pushforward on this
domain and the coefficient is nonnegative.

`isFrameUnfolding_of_orbitProduct` combines this calculation with
`isFrameUnfolding_of_orbitMeasure` for a left invariant ambient measure with
finite nonzero restriction to the given domain and a compatible inverse action.
It uses the product of the real frame measure and the supplied finite-adelic
measure at each level. The group integration formulas are hypotheses here.
