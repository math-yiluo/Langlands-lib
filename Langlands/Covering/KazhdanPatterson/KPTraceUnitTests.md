# Local constancy and support of the tame tensor units

`kpTraceLinearTailUnit_test` gives local constancy and compact support of the
indicator of the integral subgroup at a finite place. For the cover,
`KPTraceCoverData.tameUnit_test` gives the same conclusion for the unit in
`KPTraceTailUnit` at each tame finite place.

The proof uses the elementary observation that a function constant on each of
finitely many translates of a compact open subgroup, and zero off their union,
is locally constant with compact support. The linear case uses a single set.
For the covering case, `tameLevel_compact_open` identifies the lifted subgroup
with the preimage of the compact open subgroup in twisted coordinates using
`traceLocalHomeomorph` and `traceLocalEquiv_level`. The translates are indexed
by roots of unity. In cocycle coordinates every element over the integral
subgroup is a kernel element times a member of the lifted subgroup.
`kpTraceTailUnit_genuine` computes the transformation by the inverse
coefficient character under this multiplication. `kpTraceTailUnit_on_level`
gives the value one on the lifted subgroup. These two equalities give
constancy on each translate and also the identities used in the definition
of `IsGenuineLocalFactors`.

`kpTraceTensorFactors` collects the local hypotheses on the two families
used for the adelic tensor formula. Both families are continuous with compact
support place by place. The covering tests are genuine for the inverse
coefficient character. At almost all places the linear tests are the level
indicators, the covering tests are one on the lifted level, and the latter
are supported over the linear level. `exists_tame_tensor` constructs such a
pair by taking the units at tame finite places and zero elsewhere. The
exceptional set is finite by `eventually_kpNumberFieldTamePlaces`. This
construction is useful for extracting normalizations almost everywhere from
a factorization formula even though the associated global tests can be zero.
