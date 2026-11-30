# The norm-one model of an unramified quadratic extension

The module `Langlands.BruhatTits.IntegralModels.UnramifiedNormOneModel` (namespace
`Langlands.BruhatTits.IntegralModels.UnramifiedNormOne`) supplies the integral form that the
module `Langlands.BruhatTits.IntegralModels.NormOneTorusDepthZero` takes as data, for an
unramified extension: the ring of integers `𝒪_E` of a finite extension `E` of a
nonarchimedean local field `F` inside `SeparableClosure F`. For a quadratic unramified `E/F`
it constructs relative-component model data of the norm-one torus `R¹_{E/F} G_m` whose
neutral integral points are all of `R¹_{E/F} G_m (F)` and whose reductive quotient has `q + 1`
residue-field points, `q = Nat.card 𝓀[F]`.

Here `𝒪_E` is the Library's `LocalGalois.extensionIntegers F E`, the elements of spectral
norm at most `1`, and "unramified" is `LocalGalois.Separable.ArithmeticUnramified F E`: the
maximal ideal of the base integers generates that of `𝒪_E`, and the residue extension is
separable. Inside the module `F` carries the normed-field structure `localNormedField F`
(local instances), so that spectral norms are defined.

## The ring of integers as an `𝒪[F]`-algebra

The spectral valuation of `E` extends the canonical valuation of `F` (private instance
`spectralExtendsCanonical`, from `spectralNorm_extends` and `localNormedField_le`); this makes
`𝒪_E` an `𝒪[F]`-algebra with `𝒪[F] → 𝒪_E → E` a scalar tower (local instances
`integersAlgebra`, `integersScalarTower`).

- `baseIntegersEquiv`: the ring isomorphism between the norm-defined integers
  `LocalGalois.baseIntegers F` and `𝒪[F]`; `isIntegral_iff` says that integrality over them
  agrees.
- `isIntegralClosure`: `𝒪_E` is the integral closure of `𝒪[F]` in `E`, by
  `integral_iff_mem_spectralIntegers`.
- `integers_finite`, `integers_free`, `integers_finrank`: `𝒪_E` is a finite free `𝒪[F]`-module
  of rank `[E : F]` (`IsIntegralClosure.finite`, `IsIntegralClosure.module_free`,
  `IsIntegralClosure.rank`).
- `isLocalization`, `isPushout`, `genericEquiv`: `E` is the localization of `𝒪_E` at the
  nonzero elements of `𝒪[F]`, hence `F ⊗[𝒪[F]] 𝒪_E ≃ₐ[F] E` (`Algebra.IsPushout.equiv`).

## The closed fibre

- `closedFibre F E` is `𝒪_E / 𝔪_F 𝒪_E`, with its `𝓀[F]`-algebra structure, and
  `residueEquiv : 𝓀[F] ⊗[𝒪[F]] 𝒪_E ≃ₐ[𝓀[F]] closedFibre F E`
  (`Algebra.TensorProduct.quotIdealMapEquivQuotTensor`).
- `map_maximalIdeal`: `𝔪_F 𝒪_E` is the same ideal whether `𝔪_F` is taken in `𝒪[F]` or in
  `baseIntegers F`.
- `closedFibre_isMaximal`: for `E/F` unramified, `𝔪_F 𝒪_E` is the maximal ideal of `𝒪_E`
  (the first clause of `ArithmeticUnramified`), so `closedFibreField` makes the closed fibre a
  field, the residue field of `E`.
- `closedFibre_finrank`: the closed fibre has dimension `[E : F]` over `𝓀[F]`
  (`IsLocalRing.finrank_quotient_map`).

## Smoothness

- `hasTraceOne`: for `E/F` unramified, some element of `𝒪_E` has trace one over `𝒪[F]`. The
  residue extension is a finite extension of the finite field `𝓀[F]`, hence separable, so its
  trace is surjective (`Algebra.trace_surjective`); lift an element `b` of residue trace one.
  The trace of `b` reduces to the residue trace (`Algebra.trace_quotient_mk`), so it is a unit
  `t`, and `t⁻¹ b` has trace one.
- `normOne_smooth`: the norm-one kernel of `𝒪_E` is smooth over `𝒪[F]`, by the trace
  criterion `normOne_smooth_of_hasTraceOne`.

## Rational points are integral

- `exists_unit_of_normOne`: let `[E : F] = 2`, `S'` an `𝒪[F]`-algebra with
  `e : S' ≃ₐ[𝒪[F]] F`, and `u` a unit of `𝒪_E ⊗ S'` of tensor norm one. Then `u = c ⊗ 1` for a
  unit `c` of `𝒪_E` with `Algebra.norm 𝒪[F] c = 1`. The proof moves `u` to an element `x ∈ E`
  along `e` and `genericEquiv`; naturality of the tensor norm gives `N_{E/F}(x) = 1`. A
  quadratic extension inside `SeparableClosure F` is Galois, so the Library's
  `LocalGalois.spectralNorm_eq_one_of_algebraNorm_eq_one` gives spectral norm one for `x` and
  for `x⁻¹`; both lie in `𝒪_E`, so `x` is a unit `c` of `𝒪_E`. Its norm over `𝒪[F]` is one
  because it maps to `N_{E/F}(x) = 1` (`Algebra.norm_localization`) and `𝒪[F] → F` is
  injective.
- `integralPoints_eq_top`: for `[E : F] = 2` and `E/F` unramified, every `F`-point of
  `R¹_{E/F} G_m` is integral for `normOneModel F 𝒪_E E genericEquiv normOne_smooth`. This is
  `NormOneModel.integralPoints_eq_top` of
  `Langlands.BruhatTits.IntegralModels.NormOneModelIntegralPoints` with the previous result as
  its hypothesis.

## The standard quotient data

`exists_quotientData`: for `[E : F] = 2` and `E/F` unramified there are
`D' : RelativeComponentModelData 𝒪[F] F (WeilGm.normOne (CommRingCat.of F) E)` and
`Q' : SpecialFibreQuotientData D'` with `Q'.IsReductiveQuotient`,
`D'.neutral.integralPoints = ⊤` and `Nat.card (rationalPoints Q'.quotient) = q + 1`. These
are `normOneModelData` and the identity quotient `normOneQuotientData` of
`NormOneTorusDepthZero` for `B = 𝒪_E`, `k'` the closed fibre (a field of degree `2` over
`𝓀[F]`) and `eκ = residueEquiv`. The quotient is reductive by
`normOneQuotientData_isReductiveQuotient`; the count is
`normOne_index_positivePoints_subgroupOf_of_finrank_eq_two` (the index of `G(F)^{0+}` in
`G^0(𝒪)` is `q + 1`) combined with `localField_index_positivePoints_subgroupOf` (that index is
the number of residue-field points of the quotient).

## Provenance

The statements are standard facts about unramified quadratic extensions of local fields and
their norm-one tori: `𝒪_E` is finite étale over `𝒪_F`, its norm-one kernel is a torus over
`𝒪_F` with special fibre the norm-one torus of `𝔽_{q²}/𝔽_q`, which has
`(q² - 1)/(q - 1) = q + 1` points, and every norm-one element of `E` is a unit of `𝒪_E`. The
module is derived; the proofs are the internal arguments described above.
