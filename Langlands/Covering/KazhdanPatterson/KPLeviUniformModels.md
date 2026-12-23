# Uniform spherical models on the discrete Levi spectrum

At a tame place `v`, `S.IsSphericalAt v hv` means that the summand has a
nonzero vector fixed by the split Levi level. Suppose the first Mezo
assumption holds and the ambient rank is greater than one. At places
satisfying `C.HasUniformLevels v`, `S.localizedInductionAt` realizes
`S.parameters v` by normalized induction for any uniformizer whenever
`S.IsSphericalAt v hv` holds. The exceptional set for the level condition
is finite by `eventually_uniformLevels` and independent of `S`.

For blocks of size greater than one, `fullBlockInclusion_fixed` supplies
nonvanishing at the full lifted block level. `factor_place_bounds` then
gives scalar compression on the determinant-power subgroup. Transporting
this through `traceLocalEquiv` gives the scalar test in twisted coordinates.
For singleton blocks the power subgroup already acts by scalars. The
individual tests combine by `HasBlockScalars.levi`, so `sphericalLeviModel`
constructs the spherical model. Finally `inducedParameter_spec` identifies
its induced parameter. This is a uniform version of the argument for
`LeviSummand.sphericalModels`.
