# The outside subgroup and finite orbits

`KPTraceCoverData.outsideLift V` is `liftedLevelAway` for the union of the
finite set `V` with all infinite places. Its elements come from products of
lifted levels with identity components on that union. Their archimedean
projections are trivial, so the subgroup lies in `kpFiniteAdelicCover`.
At a place outside `V`, `traceLocalEquiv_embedding` and `traceLocalEquiv_level`
put every element of the twisted tame lift inside this subgroup under the
one-place embedding, provided `IsUniformOutside V` holds.

`RestrictedProductCocycleData.isCompact_liftedLevelAway` identifies the family
of lifts with a restricted product box. The specified components are singletons
and the remaining levels are assumed compact. The box is compact by
`kpTraceRestrictedTest.compact_box`, and the adelic quotient map is continuous.
In the trace cover `tameLevel_compact_open` supplies compactness at each
remaining place under the uniform outside hypothesis.

`finite_orbit_outsideLift` takes the compact subgroup back to the finite adelic
cover with its subspace topology. By `ZCompact.finite_orbit_image`, the image
of this compact set acting on any vector smooth for the finite adelic cover is
finite. This gives the orbit condition used for projection of algebraic
inducing sections. No topology on the section space is needed.
