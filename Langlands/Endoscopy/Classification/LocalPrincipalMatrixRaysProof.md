# Choosing levels and supports for principal descent

`matrixRays` proves `MatrixRaysStatement` on the fixed rational matching
datum and the two orbit charts.

`MatrixPowers.onRay` applies `matrixNormRay` to the rational coordinates.
This supplies the action on the radical and the block scalar identity at
every power. The topological support of a Schwartz–Bruhat test is compact.
Use that set in `rationalChamber` to pass from `OnRay` on its translates
to `OnRay` on the prescribed rational chambers.

For `Ordinary.MatrixRay.level`, openness of the kernel of the inverse
half modulus gives the required neighborhood for the weight. Apply
`Descent.ordinaryRay` to the fixed block embedding. Its central element
equals the prescribed one by injectivity of the embedding and the
parabolic chart. Choose a sufficiently deep level for the test and
apply the preceding support argument. The group inclusion and radical
of the chart agree with the ordinary ones, so this level gives a level
of the ordinary parabolic with the same compact preimage.

For `CutLevi.MatrixRay.level`, apply `cutRay` in the target matrix
coordinates. The Levi equivalence identifies the translating element
with the prescribed one. Equivariance of the chart and `newTwist`
give its invariance under the Levi twist from the fixed block scalar
hypothesis. The diagonal and radical equations of `CutLevi` identify
the two matrix subgroups needed for `MatrixPowers.onRay`.

Finally choose an ordinary level for the test at each Weyl label.
Intersect the finitely many eventual support assertions with the
twisted one and the eventual geometric comparisons. The central
elements agree with those in the given `CentralRay` data, so the same
characters and chamber subsets witness `RationalRays`. With no labels
the universal ordinary assertions hold vacuously.
