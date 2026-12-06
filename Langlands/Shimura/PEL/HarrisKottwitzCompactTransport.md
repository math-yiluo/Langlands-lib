# Compact transport for the Harris norm-one chart

The stabilizer of the Harris homomorphism has a positive scalar coordinate and
a unitary coordinate. The map `harrisReindexedCompactProjection` composes
`harrisCompactProjection` with `harrisUnitaryCompactPlaceReindex` to express the
unitary coordinate in a new indexing of the real places. The unitary compact
inclusion, taken back through the stabilizer chart, is a continuous section.
Its image has multiplier one, so the projection is surjective.

When the norm-one group has positive multiplier, the inclusion formula for
`harrisKInfinityUnitaryProjection` identifies the unitary coordinate with the
reindexed norm-one chart of the normalized stabilizer element. The two charts
send real scalar points to scalar matrices and preserve the multiplier. It
follows from `extendNormOneAction_apply` that the full stabilizer acts as the
unitary compact projection followed by a scalar twist from the given central
character. On the compact section the twist is trivial.

Every vector in a stabilizer orbit is therefore a scalar multiple of a vector
in the unitary compact orbit, and the section realizes the entire unitary compact
orbit. Their complex spans and their finite vectors coincide. Restricting a
continuous finite-dimensional stabilizer representation along the section embeds
its space of intertwiners into the space of intertwiners for the unitary compact
subgroup. This proves admissibility of the transported action from admissibility
of the unitary action.
