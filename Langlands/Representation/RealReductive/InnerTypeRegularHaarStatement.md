# Full measure of the regular locus for groups of inner type

For an inner-type linear real reductive group, `InnerTypeRegularHaarStatement`
asserts almost everywhere nonvanishing of its Weyl discriminant for any Borel
Haar measure on the group and for any Borel Haar measure on its norm-one
subgroup. Both clauses use the discriminant of the ambient group. They
include all components.

This is a consequence of the Library's
`measure_zero_not_isHarishChandraRegular_of_harishChandraClass`,
`RealReductiveGroup.isHarishChandraClass` and the comparison of the two
notions of regularity via the least nonzero shifted characteristic
coefficient. The second clause follows by applying the first to the
norm-one group, using `zeroReductive_isInnerType` and
`isRegular_zeroReductive_iff`. It allows one to work on the regular
locus when integrating an extended reciprocal Weyl denominator.
