# Enveloping algebras of the Harris similitude group at infinity

Let `D : CentralSimpleUnitaryData E K A n` be central simple algebra data
with Harris signature charts `C`, and assume that the similitude group scheme
`D.rationalGroupScheme` is smooth of relative dimension `d` over `ℚ`
(hypothesis `hsmooth`). Two actions of an enveloping algebra on smooth
functions are available:

- on the similitude side, `U(𝔤_ℂ)` with `𝔤_ℂ = ℂ ⊗_ℝ D.realLieAlgebra` acts
  on the smooth functions `D.smoothFunctions` on `GG(ℝ) × GG(𝔸_f)` by right
  derivatives in the archimedean variable
  (`CentralSimpleUnitaryData.envelopingAction`, module
  `Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions`), and its centre
  `Z(𝔤_ℂ) = D.EnvelopingCenter` acts by `centerAction`;
- on the group-scheme side, the complex enveloping algebra
  `AdelicEnvelopingAlgebra ℚ D.rationalGroupScheme hsmooth` of Mathlib's Lie
  algebra `GroupLieAlgebra` of `GG(𝔸_{ℚ,∞})` acts on the plot-smooth functions
  `InfinitePlotSmoothFunctions` on `GG(𝔸_{ℚ,∞})`
  (`InfiniteAdelicGroupPoints.plotSmoothEnvelopingAction`, module
  `Langlands.Automorphic.GroupSchemeEnvelopingAction`), and its centre
  `AdelicEnvelopingCenter` acts by `plotSmoothCenterAction`. Both take a proof
  `hcalc` of `AdelicDifferentialCommutator`, which the Library proves in
  general (`adelicDifferentialCommutator_of_smooth`); being a proposition,
  any proof gives the same action.

The module identifies the two enveloping algebras and their centres, and
shows that restricting a function to a slice `GG(ℝ) × {y}` and pulling it back
along `D.infiniteAdelicPointsContinuousEquiv : GG(𝔸_{ℚ,∞}) ≅ GG(ℝ)` (module
`Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints`) intertwines the
actions. As a consequence the two notions of `Z(𝔤_ℂ)`-finiteness agree.

## Statements

- `CentralSimpleUnitaryData.contMDiff_comp_of_isSmoothReal`: if
  `f : GG(ℝ) → ℂ` is smooth in linear coordinates of `ℝ ⊗_ℚ A`
  (`AlgebraInvolution.IsSmoothReal`), then
  `x ↦ f(D.infiniteAdelicPointsContinuousEquiv x)` is infinitely
  differentiable on the manifold `GG(𝔸_{ℚ,∞})`
  (`InfiniteAdelicGroupPoints.smoothChartedSpace`). This is the converse of
  `CentralSimpleUnitaryData.isSmoothReal_of_isPlotSmooth` (module
  `Langlands.Shimura.Unitary.SimilitudePlotSmooth`).

- `CentralSimpleUnitaryData.isPlotSmooth_slice` and
  `CentralSimpleUnitaryData.adelicSlice hsmooth y`: for `y ∈ GG(𝔸_f)`, the
  complex linear map sending a smooth function `φ` on `GG(ℝ) × GG(𝔸_f)` to the
  plot-smooth function `x ↦ φ(ι x, y)` on `GG(𝔸_{ℚ,∞})`, where `ι` is
  `D.infiniteAdelicPointsContinuousEquiv` (`adelicSlice_apply_coe`).
  `eq_zero_of_adelicSlice`: a smooth function all of whose slices vanish is
  zero.

- `CentralSimpleUnitaryData.adelicSlice_smoothDerivative`: for
  `X ∈ D.realLieAlgebra`, the slice of the right derivative `R_X φ` is the
  derivative `plotSmoothDifferential` of the slice of `φ` along
  `adelicLieVector X` (module
  `Langlands.Shimura.Unitary.SimilitudeAdelicDerivative`).

- `CentralSimpleUnitaryData.complexAdelicLieEquiv`: the isomorphism of complex
  Lie algebras `𝔤_ℂ ≃ ℂ ⊗_ℝ GroupLieAlgebra` obtained by extending scalars in
  `D.adelicLieEquiv` (module
  `Langlands.Shimura.Unitary.SimilitudeAdelicLieAlgebra`);
  `complexAdelicLieEquiv_tmul`: it sends `z ⊗ X` to `z ⊗ adelicLieVector X`.

- `CentralSimpleUnitaryData.envelopingEquiv`: the isomorphism of complex
  algebras `D.EnvelopingAlgebra ≃ AdelicEnvelopingAlgebra` induced by
  `complexAdelicLieEquiv`; `envelopingEquiv_ι`: on generators it is
  `ι x ↦ ι(complexAdelicLieEquiv x)`.

- `CentralSimpleUnitaryData.envelopingEquiv_mem_center_iff` and
  `centerEquiv`: `envelopingEquiv u` is central exactly when `u` is, and the
  restriction is an isomorphism of complex algebras
  `D.EnvelopingCenter ≃ AdelicEnvelopingCenter` (`coe_centerEquiv`).

- `CentralSimpleUnitaryData.adelicSlice_smoothLie`,
  `adelicSlice_envelopingAction` and `adelicSlice_centerAction`: for every
  `y`, every smooth `φ` and every `x ∈ 𝔤_ℂ`, `u ∈ U(𝔤_ℂ)`, `z ∈ Z(𝔤_ℂ)`,

  `adelicSlice y (smoothLie x φ) = complexPlotSmoothLieAction (complexAdelicLieEquiv x) (adelicSlice y φ)`,

  `adelicSlice y (envelopingAction u φ) = plotSmoothEnvelopingAction (envelopingEquiv u) (adelicSlice y φ)`,

  `adelicSlice y (centerAction z φ) = plotSmoothCenterAction (centerEquiv z) (adelicSlice y φ)`.

- `CentralSimpleUnitaryData.finite_quotient_comap`: for an isomorphism
  `θ : R ≃ S` of commutative complex algebras and an ideal `J` of `S` of finite
  complex codimension, `θ⁻¹(J)` has finite complex codimension in `R`.

- `CentralSimpleUnitaryData.isCenterFinite_iff_adelicSlice`: a smooth
  function `φ` on `GG(ℝ) × GG(𝔸_f)` is `Z(𝔤_ℂ)`-finite (`D.IsCenterFinite C φ`)
  exactly when there is an ideal `J` of `AdelicEnvelopingCenter` of finite
  complex codimension such that `plotSmoothCenterAction z (adelicSlice y φ) = 0`
  for every `z ∈ J` and every `y ∈ GG(𝔸_f)`. The right side is the form in
  which `𝔷`-finiteness enters the Library's group-scheme automorphy condition
  (`Langlands.Automorphic.GroupSchemeFunctions.IsCenterFiniteFunction`).

## Proof

The arguments are direct and do not follow a specific source.

`contMDiff_comp_of_isSmoothReal`. Fix `x₀`. Smoothness of `f` in the
coordinates `c` of the basis `1 ⊗ D.rationalBasis` gives an open set `Ω`
containing the coordinates of `ι x₀` and a function `F` infinitely
differentiable on `Ω` with `f = F ∘ c` on the points whose coordinates lie in
`Ω`. The coordinate map `x ↦ c(ι x)` is smooth on `GG(𝔸_{ℚ,∞})` by
`contMDiff_similitudeValues`, so its preimage of `Ω` is an open neighbourhood
of `x₀` on which `f ∘ ι = F ∘ c ∘ ι`, a composite of smooth maps.

`isPlotSmooth_slice` follows with
`InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff`. In
`eq_zero_of_adelicSlice`, the value of `φ` at `(x, y)` is the value of the
slice at `y` at `ι⁻¹ x`.

`adelicSlice_smoothDerivative` is `rightDerivative_comp_symm` applied to the
smooth slice `f = φ(ι(·), y)`, using that `f ∘ ι⁻¹ = φ(·, y)`.

`complexAdelicLieEquiv` is built from the complex Lie algebra homomorphisms
`Langlands.Algebra.ComplexLieExtension.extendLieHom` of `adelicLieEquiv` and of
its inverse; they are mutually inverse on pure tensors, hence everywhere by
induction on tensors. `envelopingEquiv` is built from the two lifts given by
the universal property of the enveloping algebra; the composites are the
identity because they agree on generators
(`UniversalEnvelopingAlgebra.hom_ext`). The centre statement uses only that
`envelopingEquiv` is an isomorphism of algebras: `u` commutes with every
element exactly when its image does.

`adelicSlice_smoothLie`. On a pure tensor `z ⊗ X`, both sides are `z` times
the two sides of `adelicSlice_smoothDerivative`
(`smoothLie_tmul`, `complexPlotSmoothLieAction_tmul`); both sides are additive
in `x`. `adelicSlice_envelopingAction` follows by induction over the
enveloping algebra (`Langlands.Archimedean.InfinitesimalCharacter.envInduction`):
scalars act as scalars on both sides, generators by the previous statement
(`envelopingAction_ι`, `plotSmoothEnvelopingAction_generator`), and both
sides are multiplicative and additive in `u`. The centre statement is the
special case `u = z`.

`finite_quotient_comap`. The linear isomorphism `θ` carries `θ⁻¹(J)` onto
`J`, so it induces a linear isomorphism of the quotients
(`Submodule.Quotient.equiv`).

`isCenterFinite_iff_adelicSlice`. The Library characterizes
`Z(𝔤_ℂ)`-finiteness by an annihilating ideal of finite codimension
(`isCenterFinite_iff_exists_ideal`). An ideal of `D.EnvelopingCenter` is moved
to `AdelicEnvelopingCenter` by the inverse image under `centerEquiv⁻¹`, and
back by the inverse image under `centerEquiv`; both preserve finite
codimension. The annihilation conditions correspond by
`adelicSlice_centerAction`, together with `eq_zero_of_adelicSlice` in the
direction from slices to `φ`.
