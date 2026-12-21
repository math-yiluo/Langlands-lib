# The signed Levi deformation in polynomial orbit coordinates: proof

`Unramified.orbitDeformation` proves
[`OrbitDeformationStatement`](OrbitDeformation.md), the reduction of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, for a single orbit chart in characteristic zero. It combines three
results.

1. `orbitProducts : OrbitProductsStatement` from
   [OrbitDeformationReduction](OrbitDeformationReduction.md). For every tuple
   of norms, the orbital integral of the product of their logarithms is a
   radical term of the same degree bound. It is also successively integrable
   near one in general position. The witness is the chart that lists the
   selected polynomial vectors. Integrability comes from the change of
   variables `RadicalOrbit.term_integrable_eq`.
2. `orbitReduction_of` from the same module. It derives
   `OrbitReductionStatement` from `RootHullStatement` and
   `SignedLeviStatement`. At almost every point of the nonzero test locus,
   the signed regrouping turns the signed sum of intermediate weights into
   the modified weight. The modified heights form a chamber family, so
   `LogStatement` expands that weight in products of logarithms of the chart
   norms. Its coefficients depend on neither the point nor the parameter.
   The two finite sums are then moved through the three successive
   integrals, using the integrability of the intermediate weights and of the
   products.
3. The two hypotheses of `orbitReduction_of` are supplied by
   `ChamberWeight.rootHull : RootHullStatement` from
   [RootWeightProof](RootWeightProof.md) and by the second component of
   `ChamberWeight.leviWeight : LeviWeightStatement` from
   [LeviWeightProof](LeviWeightProof.md).

The details of the first two steps are on the page of
[OrbitDeformationReduction](OrbitDeformationReduction.md).
