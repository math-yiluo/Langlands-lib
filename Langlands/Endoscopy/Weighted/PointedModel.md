# Local Lie families for the two groups of a pointed datum

Fix a pointed datum, a finite unramified quotient and real coordinate
frames for the ambient and endoscopic cocharacter spaces. The two actions
on the based root data are the original ambient action and the one on
the endoscopic group defined by the pointing. The common parameter uses
the Weyl twist as in `PointedRestriction`.

`PointedDatum.exists_prescribed_data` works over any nonarchimedean local
field. It starts with integral `LocalLevi` models for the full root sets
whose Levi groups are quasi-split. On each side, `localLieFamily` with
`rationalPinned` and `leviHeightStatement` gives a family with integral
and standard measures. The centralizer condition comes from
`GeometricLie.weylUnitCentralizer`. The two families then give good
comparison data by `PointedDatum.unweightedData_good`, which uses the
ambient class weights from `PointedCharacter`.

In positive characteristic prime to the ambient Weyl order,
`PointedDatum.exists_good_data` also constructs the models. The inclusion
of the root subsystem cut out by the pointed element gives an injective
homomorphism of Weyl groups by `weylInclusion_injective`. Hence the
endoscopic Weyl order divides the ambient one. Each based action
preserves its simple roots, so `invariantLeviDirections` supplies a
regular invariant direction. The zero functional cuts out the full
Levi. This gives the hypotheses of `FullLeviTransferProof.family` on
each side. Its normalization supplies the comparison data and
quasi-splitness of both ambient groups. Neither ellipticity nor a
divisibility restriction on the order of the quotient is required.

`PointedDatum.laurentData` chooses such data over the Laurent series
field of the residue field, with the quotient from `ComparisonFields.laurent`.
`WaldspurgerGood.weyl_order` gives the prime exclusion from the common
rank bound. `laurentData_spec` records the properties of this single
choice, independent of the integral regular parameter. Identifying
the orbital sums of these models with Ngô's comparison is a separate
geometric assertion.
