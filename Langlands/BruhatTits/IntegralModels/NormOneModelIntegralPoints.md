# Integral points of the norm-one model

The module `Langlands.BruhatTits.IntegralModels.NormOneModelIntegralPoints` (namespace
`Langlands.BruhatTits.IntegralModels.NormOneModel`) gives a criterion for every rational point
of a norm-one torus to be integral for the norm-one model of an integral form.

The setting is that of `Langlands.BruhatTits.IntegralModels.NormOneTorusDepthZero`: `F` is a
nonarchimedean local field, `E` a finite-dimensional `F`-algebra that is a field, `B` a finite
free `𝒪[F]`-algebra with an `F`-algebra isomorphism `eF : F ⊗[𝒪[F]] B ≃ₐ[F] E`, and `hB`
says that the norm-one kernel `WeilGm.normOne (CommRingCat.of 𝒪[F]) B` is smooth over `𝒪[F]`.
Then `normOneModel F B E eF hB` is the integral model `R¹_{B/𝒪[F]} G_m` of
`R¹_{E/F} G_m = WeilGm.normOne (CommRingCat.of F) E`.

## Main result

`NormOneModel.integralPoints_eq_top`: assume `hconst`: for every `𝒪[F]`-algebra `S'` with an
`𝒪[F]`-algebra isomorphism `S' ≃ₐ[𝒪[F]] F`, every unit `u` of `B ⊗[𝒪[F]] S'` with
tensor norm one (`Langlands.Algebra.tensorNormUnits _ B S' u = 1`) has the form
`u = c ⊗ 1` for a unit `c` of `B` with `Algebra.norm 𝒪[F] c = 1`. Then
`(normOneModel F B E eF hB).integralPoints = ⊤`: every `F`-point of `R¹_{E/F} G_m` comes from
an `𝒪[F]`-point of the model.

The hypothesis is stated for every `S'` isomorphic to `F` because the global sections of
`Spec F` used by the points functor are such an algebra
(`RamifiedQuadraticData.genericSectionsEquiv`), and not literally `F`.

## Supporting declarations

- `genericTensorEquiv`, `genericNormOneEquiv`, `genericNormOneEquiv_apply`: the identification
  of norm-one units of `B ⊗ Γ` with those of `E ⊗ Γ`, for `Γ` the global sections of
  `Spec F`, by base change (`normOneTensorEquiv`) followed by `eF`
  (`normOneCongrUnitsEquiv`).
- `integralPointMap_points`: under the points equivalences `normOnePointsEquiv`, the
  integral-point map of `normOneModel` is restriction of norm-one units to the generic point
  (`normOneUnitsRestrict`) followed by `genericNormOneEquiv`. The proof unfolds the generic
  isomorphism of `normOneModel` and uses `normOneAlgebraBaseChangeIso_hom_points`,
  `baseChangePointsEquiv_baseChangeSectionHom`, `normOnePointsEquiv_naturality` and
  `normOneCongrIso_hom_points`.
- `constantNormOne S c hc`: for a unit `c` of `B` of norm one, the norm-one unit `c ⊗ 1` of
  `B ⊗ S`; its tensor norm is the image of `Algebra.norm 𝒪[F] c` by naturality of the tensor
  norm (`Langlands.Algebra.tensorNorm_naturality`).
- `normOneUnitsRestrict_constantNormOne`: constant norm-one units are fixed by restriction
  along any morphism of test objects.

## Proof of the main result

Let `g` be an `F`-point. Transport it to a norm-one unit of `B ⊗ Γ` by the inverse of
`genericNormOneEquiv`; by `hconst` this unit is `c ⊗ 1` with `c` a norm-one unit of `B`. The
constant unit `constantNormOne _ c hc` over `𝒪[F]` is an `𝒪[F]`-point of the model, and its
restriction to the generic point is again `c ⊗ 1`
(`normOneUnitsRestrict_constantNormOne`). By `integralPointMap_points` its image under the
integral-point map is `g`.

## Provenance

The plumbing generalizes the corresponding argument for the ramified quadratic data in
`Langlands.BruhatTits.IntegralModels.RamifiedQuadraticNormOne` from that specific integral
form to an arbitrary `B`; only the hypothesis `hconst` depends on `B`. For `B` the ring of
integers of an unramified quadratic extension, `hconst` is proved in
`Langlands.BruhatTits.IntegralModels.UnramifiedNormOneModel`.
