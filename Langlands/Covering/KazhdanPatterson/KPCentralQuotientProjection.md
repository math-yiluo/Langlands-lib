# The finite projection between the two central quotients

`kpCentralQuotientProjection` sends a class modulo the center of the cover
to the corresponding class modulo the center of the linear group. This
map is useful for pulling orbital estimates back from the linear group,
since `projection_centralConj` intertwines the two conjugation maps.

The cover projection is surjective, so it sends central elements to central
elements. An element in the kernel of the induced map has scalar projection.
Two lifts of the same scalar differ by a central element, and scalar
$n$th powers have central lifts by `scalarPowerLift_mem_center`.
Thus representatives for $F^\times/(F^\times)^n$ suffice to cover the
kernel. This group is finite by `finiteIndex_range_powMonoidHom` for a
nonarchimedean local field with $n$ nonzero in the field.

The induced map is continuous, open and surjective by the corresponding
properties of the cover projection and the quotient maps. The finite kernel
then gives properness by `Global.isProperMap_groupHom_of_finiteKernel`.
Consequently the pushforward of any Borel Haar measure on the first
quotient is Haar on the second.
