# The real angle chart in an adelic cover

Insertion of the group at a real or complex place is a homeomorphism
onto its image. Its inverse is evaluation at the chosen place.
Restricting a covering projection to the preimage of that image
and evaluating at the chosen place gives a covering map to the local group.
For the Kazhdan–Patterson datum, `kpNumberFieldAdelicProjection_isCoveringMap`
transports the covering property from the adelic points of the group scheme
to the matrix group. The theorem uses `D.adelicTopology`, openness of the
lifted levels at almost all places, and the local homeomorphism property of
the local projections. The adelic covering property is stated in Kazhdan and
Patterson, [*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§II.1, p. 107.

For a covering projection and adjacent indices \(i,j\),
`kpAdelicRealAngleChart` takes the adjacent upper transvection from the
adelic unipotent lift of the upper block with cut immediately after \(i\).
Its projection is the transvection with parameter supported at the
real place. The uniqueness of
lifts in `kpRealRankOneAngleLift` gives the cotangent chart in the restricted
cover, and the subgroup inclusion gives the asserted equality in the
adelic cover. This chart gives coordinates for the real simple-reflection
integral in Kazhdan and Patterson,
[*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§I.6, pp. 101–102.
