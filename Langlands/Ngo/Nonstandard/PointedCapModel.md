# A cap model for the pointed action

This combines the cocharacter and support arguments motivated by Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.5 and 6.5 and Theorem 7.8.3. It separates the [rank comparison](GoodPicardRanks.md) from the geometric action on the direct image.

For a pointed action with component reduction modulo $n$, `PointedAction.HasLiftedCaps` takes a chart $j$, a dimension $d$ and a pairing on the degree $-1$ sheaf of a complex $T$. The proper model has smooth source and fibres of dimension at most $d$. Its direct image has filtered perverse cohomology, split geometric degrees in the sense of `SplitPerverseDegrees` and the geometric total as a retract after base change. The following data use this same total.

* The component sheaf acts on degree $2d$ with a translation basis on each fibre and a trace.
* A geometric degree-two operator has invertible Lefschetz powers about $s+d$, where $s$ is the dimension of the geometric base.
* The cap map for $T$ has an alternating pairing and satisfies the ambient fibre tests. Individual cocharacter lifts realize the prescribed perverse and top operators, commute with the degree-two operator on perverse cohomology and preserve the cap map on the complex.
* The simple column tests hold for cap-compatible retracts realizing the trivial character with the specified action on the top.

`HasLiftedCaps.capModel` uses [the simultaneous operator construction](PointedCapOperators.md) and good ranks for the same pairing and dimension on a flat pullback. It gives the [finite cap model](StableCapChart.md).

`capChart_of_strata` uses monotonicity of the subgroup pairs and vanishing of the invariants on an anisotropic stratification to apply [component reduction](ComponentExponent.md) with $n$ equal to the order of the finite group. The lifted cap data are taken for this reduction. With lattice Frobenius compatibility, [the open invariant criterion](PointedOpenInvariants.md) identifies the stable grading. The result is a cap chart for the given family on the open, conditional on the stated geometric data and rank hypotheses.
