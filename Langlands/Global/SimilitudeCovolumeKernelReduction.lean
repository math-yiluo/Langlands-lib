import Langlands.Analysis.Local.HaarProductFactors
import Langlands.Global.SimilitudeCovolumeScaling
import Langlands.Global.SimilitudeSliceTraceKernelHaar
import Langlands.Global.SimilitudeSpecialUnitaryAdelic

/-! # Reduction of similitude covolumes to special unitary trace covolumes -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Module NumberField Set
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Shimura
  Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
  Langlands.GroupScheme Langlands.QuotientIntegration
open scoped ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace finiteAdelicBorel

private theorem compatible_count_smul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
    [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableMul Γ]
    [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    {μ : Measure G} {ν : Measure (LeftQuotient Γ)} (h : IsCompatible Γ μ Measure.count ν)
    {c : ℝ≥0} (hc : c ≠ 0) : IsCompatible Γ (c • μ) Measure.count (c • ν) := by
  let : ν.Regular := h.regular
  refine ⟨?_, Measure.Regular.smul ENNReal.coe_ne_top, ?_, ?_, ?_⟩
  · intro hz
    apply h.nonzero
    have hinv := congrArg (c⁻¹ • ·) hz
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] using hinv
  · intro g
    have hg := h.right_invariant g
    exact ⟨hg.measurable, by
      rw [Measure.map_smul c hg.measurable.aemeasurable, hg.map_eq]⟩
  · exact fun f hf hs => (h.averaging_integrable f hf hs).smul_measure_nnreal
  · intro f hf hs
    change (∫ q, quotientAverage Γ Measure.count f q ∂(c : ℝ≥0∞) • ν) =
      ∫ x, f x ∂(c : ℝ≥0∞) • μ
    rw [integral_smul_measure, integral_smul_measure, h.integral_formula f hf hs]

private theorem compatible_count_eq_smul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
    [DiscreteTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableMul Γ]
    [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    (hΓ : IsClosed (Γ : Set G)) {μ μ' : Measure G} {ν ν' : Measure (LeftQuotient Γ)}
    (h : IsCompatible Γ μ Measure.count ν) (h' : IsCompatible Γ μ' Measure.count ν')
    {c : ℝ≥0} (hc : μ' = c • μ) : ν' = c • ν := by
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Γ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let : (Measure.count : Measure Γ).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  simpa only [one_smul] using h.smul_eq_smul hΓ h' hc (b := 1) (one_smul _ _).symm

open scoped CategoryTheory.MonObj

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]

private local instance (σ : AlgebraInvolution ℚ B) : BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩

omit [Nontrivial B] [IsSimpleRing B] in
private theorem finite_haar_of_sliceProductMeasure (σ : AlgebraInvolution ℚ B)
    (μ₁ : Measure σ.realSlice) (μf : Measure σ.FiniteAdelicPoints)
    (h : (σ.sliceProductMeasure μ₁ μf).IsHaarMeasure) : μf.IsHaarMeasure := by
  let : T2Space (σ.Points ℝ) := σ.points_t2Space ℝ
  let : LocallyCompactSpace (σ.Points ℝ) := σ.points_locallyCompactSpace ℝ
  let : LocallyCompactSpace σ.realSlice := σ.isClosed_realSlice.locallyCompactSpace
  let : T2Space (FiniteAdeles ℚ) := Shimura.t2Space_finiteAdeles ℚ
  let : LocallyCompactSpace (FiniteAdeles ℚ) := finiteAdeles_locallyCompactSpace ℚ
  let : LocallyCompactSpace σ.FiniteAdelicPoints := σ.points_locallyCompactSpace (FiniteAdeles ℚ)
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology σ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology σ (FiniteAdeles ℚ)
  let e : (σ.realSlice × σ.FiniteAdelicPoints) ≃ₜ* σ.SlicePoints := ContinuousMulEquiv.refl _
  let : (σ.sliceProductMeasure μ₁ μf).IsHaarMeasure := h
  have hmap := e.symm.isHaarMeasure_map (σ.sliceProductMeasure μ₁ μf)
  have hprod : (σ.sliceProductMeasure μ₁ μf).map e.symm = μ₁.prod μf :=
    MeasurableEquiv.map_symm_map e.toHomeomorph.toMeasurableEquiv
  exact (haarProductFactors μ₁ μf (hprod ▸ hmap)).2

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind} {a : Bˣ} {ha : σ (a : B) = a}
  {Λ : Subring B} (C : σ.FiniteTwistTraceCylinders hσ a ha Λ)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "T" => AlgebraInvolution.rationalNormMultiplierNormOne σ hσ
local notation "p" => AlgebraInvolution.rationalNormMultiplierSliceMap b σ hσ
local notation "p'" => AlgebraInvolution.rationalTwistNormMultiplierSliceMap b σ hσ a ha
local notation "F" => AlgebraInvolution.rationalFixedCenter σ
local notation "E" => RationalCenter B

local instance : FiniteDimensional F B := Module.Finite.of_restrictScalars_finite ℚ F B

local notation "U" => UnitaryAlgebra.groupScheme E (asFirstKind σ.overRationalFixedCenter)
local notation "U'" => UnitaryAlgebra.groupScheme E
  (asFirstKind (AlgebraInvolution.adjoint σ.overRationalFixedCenter a ha))
local notation "e" => AlgebraInvolution.normMultiplierSliceKernelSpecialUnitaryEquiv b σ hσ
local notation "e'" =>
  AlgebraInvolution.twistNormMultiplierSliceKernelSpecialUnitaryEquiv b σ hσ a ha

variable (hΛ : σ.IsStableOrder Λ)

/-- The reference trace measure on the special unitary adelic group over the fixed field. -/
def FiniteTwistTraceCylinders.specialUnitaryTraceHaar : Measure (AdelicGroupPoints F U) :=
  (C.sliceKernelTraceHaar b hΛ.fg hΛ.span).map e

/-- The corresponding reference trace measure for the hermitian twist. -/
def FiniteTwistTraceCylinders.twistSpecialUnitaryTraceHaar : Measure (AdelicGroupPoints F U') :=
  (C.twistSliceKernelTraceHaar b hΛ.fg hΛ.span).map e'

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Equality of the reference special unitary quotient masses implies equality for
every trace-compatible pair of similitude slice Haar measures. -/
theorem FiniteTwistTraceCylinders.covolume_eq_of_specialUnitaryTrace
    {ζ : Measure (LeftQuotient (rationalSubgroup F U))}
    {ζ' : Measure (LeftQuotient (rationalSubgroup F U'))}
    (hζ : IsCompatible (rationalSubgroup F U) (C.specialUnitaryTraceHaar b hΛ)
      Measure.count ζ)
    (hζ' : IsCompatible (rationalSubgroup F U') (C.twistSpecialUnitaryTraceHaar b hΛ)
      Measure.count ζ')
    (hζmass : ζ Set.univ = ζ' Set.univ)
    {m : Measure σ.SlicePoints} {m' : Measure (τ).SlicePoints}
    {ν : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' : Measure (LeftQuotient (τ).rationalSliceSubgroup)}
    (hm : AreTraceCompatible σ (τ) m m')
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hν' : IsCompatible (τ).rationalSliceSubgroup m' Measure.count ν') :
    ν Set.univ = ν' Set.univ := by
  obtain ⟨μF, μF', hF, hF', hnHaar, hnHaar', hn⟩ :=
    σ.exists_traceCompatible_localTraceProducts hσ a ha Λ hΛ
  let n := σ.sliceProductMeasure σ.realSliceTraceHaar μF
  let n' := (τ).sliceProductMeasure (τ).realSliceTraceHaar μF'
  let : n.IsHaarMeasure := hnHaar
  let : n'.IsHaarMeasure := hnHaar'
  obtain ⟨scale, hd, heq, heq'⟩ := hm.exists_common_smul hn
  let quotient := scale • ν
  let quotient' := scale • ν'
  have hη : IsCompatible σ.rationalSliceSubgroup n Measure.count quotient := by
    rw [show n = scale • m from heq]
    exact compatible_count_smul hν hd.ne'
  have hη' : IsCompatible (τ).rationalSliceSubgroup n' Measure.count quotient' := by
    rw [show n' = scale • m' from heq']
    exact compatible_count_smul hν' hd.ne'
  let μD : Measure T := Measure.haar
  obtain ⟨νD, _, w, w', νU, νU', _, _, hνU, hνU', hmass, hmass'⟩ :=
    σ.rationalNormMultiplierSlice_covolume_specialUnitary_factorizations b hσ a ha hη hη' μD
  let χ := σ.rationalNormMultiplierCharacter hσ
  have hp : IsOpenMap p := σ.isOpenMap_sliceMapOfCharacter b
    (σ.rationalNormMultiplierHom b hσ) χ (σ.rationalNormMultiplierHom_comp_character b hσ)
    (σ.isOpenMap_rationalNormMultiplierHom b hσ)
  have hp' : IsOpenMap p' := (τ).isOpenMap_sliceMapOfCharacter b
    (σ.rationalTwistNormMultiplierHom b hσ a ha) χ
    (σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha)
    (σ.isOpenMap_rationalTwistNormMultiplierHom b hσ a ha)
  have hnprod := σ.isSliceProductHaar_prod σ.realSliceTraceHaar μF σ.realSliceTraceHaar_spec.1
    (finite_haar_of_sliceProductMeasure σ _ _ hnHaar)
  have hnprod' := (τ).isSliceProductHaar_prod (τ).realSliceTraceHaar μF'
    (τ).realSliceTraceHaar_spec.1 (finite_haar_of_sliceProductMeasure (τ) _ _ hnHaar')
  have hbase := σ.localSimilitudeTraceBaseMass_ne_zero Λ hΛ.fg hΛ.span
  obtain ⟨c, _, hc, hc'⟩ := C.exists_common_smul_sliceKernelTraceHaar b hΛ.fg hΛ.span
    w w' hp hp' hnprod hnprod' σ.realSliceTraceHaar_spec.2 (τ).realSliceTraceHaar_spec.2 hF hF'
    (fun v _ => inv_ne_zero (hbase v)) (fun v _ => inv_mul_cancel₀ (hbase v))
  have heU : w.kernelMeasure.map e = c • C.specialUnitaryTraceHaar b hΛ := by
    rw [hc]
    exact Measure.map_smul c (f := ⇑(e))
      ((show Continuous (⇑(e)) from (e).continuous).measurable.aemeasurable)
  have heU' : w'.kernelMeasure.map e' = c • C.twistSpecialUnitaryTraceHaar b hΛ := by
    rw [hc']
    exact Measure.map_smul c (f := ⇑(e'))
      ((show Continuous (⇑(e')) from (e').continuous).measurable.aemeasurable)
  have hU := compatible_count_eq_smul (rationalSubgroup_isClosed F U) hζ hνU heU
  have hU' := compatible_count_eq_smul (rationalSubgroup_isClosed F U') hζ' hνU' heU'
  apply (hm.covolume_eq_iff hn hν hν' hη hη').mp
  rw [hmass, hmass', hU, hU', Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
    hζmass]

end Langlands.Shimura.AlgebraInvolution
