# From an integral Levi orbit to the base count

Let $N$ be a model over the valuation ring of a Levi $M$ and let $x$ be a
rational Lie vector. `RationalLie.GeometricConjugate` uses conjugacy under
$M(F^{\mathrm{sep}})$ after extending both vectors to the separable closure.
The three conditions of `RationalLie.IntegralOrbit N x` are the following.

* The rational orbit of $x$ meets the Lie lattice of $N$.
* The integral vectors geometrically conjugate to $x$ form one orbit under
  $N(\mathcal O_F)$.
* Every compact subgroup of the rational stabilizer of each of those
  integral vectors lies in $N(\mathcal O_F)$.

These conditions isolate the geometric input in the unit-discriminant
case of Halleck-Dubé, Lemma 16.17(1), pp. 155–156. The reduction here
works for any vector satisfying them.

`IntegralOrbit.singleOrbit` transports these conditions to a row of
orbital integrals. The row uses any choice of representatives of the
rational classes, a continuous isomorphism of the point groups and an
injective equivariant map of the Lie spaces that identifies the test set
by inverse image. The integral subgroup must correspond to the row's
unit subgroup. By `GeometricLie.rationalClass_eq_iff`, the endpoint of the
representative of the identity class is rationally conjugate to $x$.
Consequently it has a translate in the test set. Every translate of any
endpoint pulls back to a geometric conjugate of $x$ by `extend_endpoint`
and `extend_smul`. Transitivity then identifies its rational class whenever
it contributes. It also gives the unit relating two integral translates.
Pulling a compact stabilizer subgroup back along the continuous inverse
preserves compactness, and injectivity of the Lie map detects stabilization.
This proves `LieSumData.SingleOrbit` including the compact subgroup bound.

For `LocalLieFamily.singleBaseOrbit_of_integralOrbit` take the cell at
`chartVector 0`. The chart and the integral direction represent the
same centralizer, so the canonical isomorphism has underlying map
`faceMap`. The endpoint maps to `facePoint`. A closed immersion of $N$
into the ambient model extending the Levi inclusion identifies the two
inverse images by `IntegralModel.Hom.integralPoints_eq_comap` and
`IntegralModel.Hom.mem_lieLattice_iff`. Hence the contributing class is
`LocalLieFamily.distinguished` in the cell of `BaseLeviCount`.
