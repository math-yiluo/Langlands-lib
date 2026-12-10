# Self-dual measures on the commutants of one factor of a split chart

Let `C : SplitChartCyclicFactor D q e` be continuous cyclic coordinates on the factor
`R = K_w ⊗[ℚ_p] L` of a split chart, with field factor `L'`, cyclic generator `τ = C.frobenius`
of `L'` over `F = K_w`, and coordinates `c : R ≅ L'^{m+1}`. This `τ` is the automorphism of `L'`
induced by one full cycle of the tensor Frobenius. In general it is not the relative arithmetic
Frobenius of `L'` over `F`. For `z ∈ GL_{r+1}(R)` with coordinate matrices `z_0, …, z_m`, ordered product `ẑ = z_0 ⋯ z_m` and fixed algebra `S[z]` of `X ↦ ẑ τ(X) ẑ⁻¹` in
`M_{r+1}(L')`, and for `y ∈ GL_{r+1}(K_w)` with commutant `O[y]`, this module expresses the unit
Haar measures of the self-dual measures of the trace forms `factorCommutantTraceForm` and
`factorTwistedCommutantTraceForm` (module `KottwitzSplitChartFactorSingularStatement`) as products
of reduced-trace unit Haar measures.

## Main declarations

- Local instances `splitPlaceFieldBaseAlgebraM`, `splitPlaceField_finiteDimensionalM`,
  `splitPlaceField_isSeparableM`, `splitPlaceField_isModuleTopologyM`: `K_w` is a finite separable
  extension of `ℚ_p` with its module topology.
- `factorTwistedCommutantOver`, `factorTwistedCommutantAlgebra`: the twisted commutant
  `{X | z Φ(X) = X z}` as an algebra over `F = K_w`.
- `factorTwistedCommutantTraceFormOver`: the `F`-form `(X, Y) ↦ [L : ℚ_p]⁻¹ Tr_{R/F}(tr(X Y))`;
  `factorTwistedCommutantTraceForm_eq_trace`: its trace to `ℚ_p` is `factorTwistedCommutantTraceForm`
  (transitivity of traces in `ℚ_p ⊆ K_w ⊆ R`).
- `factorCommutantAlgebra`, `factorCommutantFixedEquiv`: the commutant of `y` as an `F`-algebra and
  as the fixed algebra of the adjoint action of `y`.
- `factorCommutantTraceFormOver`: the `F`-form `(X, Y) ↦ tr(X Y)` on the commutant;
  `factorCommutantTraceForm_eq_trace`: its trace to `ℚ_p` is `factorCommutantTraceForm`.
- `factorCommutant_selfDual_eq_pi` (**self-dual measures on the commutant in product
  coordinates**): let `e_A` identify `O[y]` with a product of central simple algebras `A_i` over
  finite separable extensions `K_i` of `F`, so that the matrix trace becomes
  `∑ Tr_{K_i/F}(c_i · Trd(Y_i))` with `c_i ≠ 0`. Then the unit Haar measure of the self-dual
  measure of `factorCommutantTraceForm` for `ψ`, carried to `∏ A_iˣ`, is the product of the
  reduced-trace unit Haar measures for the characters `t ↦ ψ(Tr_{K_i/ℚ_p}(c_i t))`.
- `groupEquiv_val_eq`, `twistedCommutantFieldEquiv`, `factorTwistedCommutantFieldEquiv` (**the
  twisted commutant as the field fixed algebra**): the zeroth cyclic coordinate is an isomorphism
  of `F`-algebras from the twisted commutant of `z` onto `S[z]` (the general
  `twistedCommutantFirstCoordinateEquiv` of module `CyclicProductTwistedCommutant`).
- `fieldUnitEmbedding_factorTwistedCommutantFieldEquiv`: on units, this identification is
  compatible with the identification `fieldCentralizerEquiv` of the twisted centralizers.
- `factorTwistedCommutant_selfDual_eq_pi` (**self-dual measures on the twisted commutant in product
  coordinates**): let `e_B` identify `S[z]` with a product of central simple algebras `B_i` over
  finite separable extensions `K_i` of `F`, so that `[L' : F]⁻¹ Tr_{L'/F}(tr Y)` becomes
  `∑ Tr_{K_i/F}(c_i · Trd(Y_i))` with `c_i ≠ 0`. Then the unit Haar measure of the self-dual measure
  of `factorTwistedCommutantTraceForm` for `ψ`, carried to `∏ B_iˣ`, is the product of the
  reduced-trace unit Haar measures for the characters `t ↦ ψ(Tr_{K_i/ℚ_p}(c_i t))`.

## Proofs

Both product statements follow the same pattern. The `ℚ_p`-form is `Tr_{F/ℚ_p}` of the `F`-form
(`factorCommutantTraceForm_eq_trace`, `factorTwistedCommutantTraceForm_eq_trace`), so its
self-dual measure for `ψ` is the self-dual measure of the `F`-form for the trace pullback of `ψ`
to `F` (`pairingSelfDualMeasure_eq_tracePullback`). In the product coordinates the `F`-form is the
orthogonal sum of the forms `Tr_{K_i/F}(c_i · Trd(X_i Y_i))`, and
`map_map_unitHaarOfAdditive_selfDual_eq_pi_reducedTraceUnitHaar` (module
`ScaledReducedTraceMeasures`) gives the product. For the twisted commutant, the trace identity
`Tr_{R/F}(tr X) = (m + 1) Tr_{L'/F}(tr X_0)` (`algebraTrace_trace_eq_of_twistedCommutant`) and
`[L : ℚ_p] = [R : F] = (m + 1) [L' : F]` show that `[L : ℚ_p]⁻¹ Tr_{R/F}(tr(X Y))` is
`[L' : F]⁻¹ Tr_{L'/F}(tr(X_0 Y_0))` under the zeroth coordinate.

## Origin

The normalization of Haar measures on centralizers by self-dual measures of trace forms
(A. Weil, *Basic Number Theory*, Chapter VII, for self-dual measures; the trace forms are those
of the statement module), computed in the product decomposition of the commutants.
