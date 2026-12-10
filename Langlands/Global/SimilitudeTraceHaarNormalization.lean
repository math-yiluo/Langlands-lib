import Langlands.Global.SimilitudeCovolumeScaling
import Langlands.Global.SimilitudeLocalOrderHaarTransport

/-! # Local trace normalization of similitude Haar measures -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ : AlgebraInvolution ℚ B)

local notation "V" => Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "LieV" s:max v:max =>
  AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange s (K v))
local notation "GroupV" s:max v:max =>
  AlgebraInvolution.similitudes (AlgebraInvolution.baseChange s (K v))

private local instance (v : V) : TopologicalSpace (K v ⊗[ℚ] B) := moduleTopology (K v) _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (LieV s v) :=
  borel _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (GroupV s v) :=
  borel _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : BorelSpace (GroupV s v) :=
  ⟨rfl⟩

attribute [local instance] finiteAdelicBorel

/-- At a finite place, an additive Haar measure in the trace normalization
determines a group Haar normalization matching sufficiently deep congruence
volumes. -/
theorem exists_localSimilitudeHaar_congruenceVolumeFactor_one (v : V)
    (μ : Measure (LieV σ v)) (hμ : σ.HasLocalLieTraceNormalization v μ) :
    ∃ ν : Measure (GroupV σ v), ν.IsHaarMeasure ∧
      σ.HasLocalCongruenceVolumeFactor v μ ν 1 := by
  let : LocallyCompactSpace (K v) :=
    AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
  let : IsTopologicalRing (K v ⊗[ℚ] B) := IsModuleTopology.isTopologicalRing (K v) _
  let : T2Space (GroupV σ v) := σ.points_t2Space (K v)
  let : LocallyCompactSpace (GroupV σ v) := σ.points_locallyCompactSpace (K v)
  let ρ : Measure (GroupV σ v) := Measure.haar
  have : ρ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (GroupV σ v)).IsHaarMeasure
  obtain ⟨c, hc, hlevel⟩ := σ.exists_localCongruenceVolume_level v μ hμ ρ
  have hc' : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  refine ⟨(c : ℝ≥0∞)⁻¹ • ρ, Measure.IsHaarMeasure.smul ρ
    (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) (ENNReal.inv_ne_top.mpr hc'), one_pos, ?_⟩
  intro Λ hfg hspan
  obtain ⟨M, hM, hMvol⟩ := hlevel Λ hfg hspan
  refine ⟨M, hM, fun N hN hdiv => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, hMvol N hN hdiv, ← mul_assoc,
    ENNReal.inv_mul_cancel hc' ENNReal.coe_ne_top]
  simp

variable [IsSimpleRing B]

/-- The local additive Haar measure associated with the rational regular trace form. -/
def localLieTraceHaar (v : V) : Measure (LieV σ v) :=
  (σ.exists_hasLocalLieTraceNormalization v).choose

omit [Nontrivial B] in
theorem localLieTraceHaar_spec (v : V) :
    σ.HasLocalLieTraceNormalization v (σ.localLieTraceHaar v) :=
  (σ.exists_hasLocalLieTraceNormalization v).choose_spec

/-- The local similitude Haar measure with the same volume as the trace
normalized Lie measure on sufficiently deep congruence lattices. -/
def localSimilitudeTraceHaar (v : V) : Measure (GroupV σ v) :=
  (σ.exists_localSimilitudeHaar_congruenceVolumeFactor_one v
    (σ.localLieTraceHaar v) (σ.localLieTraceHaar_spec v)).choose

theorem localSimilitudeTraceHaar_spec (v : V) :
    (σ.localSimilitudeTraceHaar v).IsHaarMeasure ∧
      σ.HasLocalCongruenceVolumeFactor v (σ.localLieTraceHaar v) (σ.localSimilitudeTraceHaar v) 1 :=
  (σ.exists_localSimilitudeHaar_congruenceVolumeFactor_one v
    (σ.localLieTraceHaar v) (σ.localLieTraceHaar_spec v)).choose_spec

/-- The real slice admits a Haar measure of density one for its regular trace form. -/
theorem exists_sliceHaar_traceDensity_one :
    ∃ μ : Measure σ.realSlice, μ.IsHaarMeasure ∧ σ.HasSliceTraceDensity μ 1 := by
  let : T2Space (σ.Points ℝ) := σ.points_t2Space ℝ
  let : LocallyCompactSpace (σ.Points ℝ) := σ.points_locallyCompactSpace ℝ
  let : LocallyCompactSpace σ.realSlice := σ.isClosed_realSlice.locallyCompactSpace
  let ρ : Measure σ.realSlice := Measure.haar
  have : ρ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure σ.realSlice).IsHaarMeasure
  obtain ⟨c, hc, hd⟩ := σ.exists_hasSliceTraceDensity ρ
  let d : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  have hdpos : 0 < d := inv_pos.mpr hc
  refine ⟨d • ρ, Measure.IsHaarMeasure.smul ρ (ENNReal.coe_ne_zero.mpr hdpos.ne')
    ENNReal.coe_ne_top, ?_⟩
  convert hd.smul d using 1
  exact (inv_mul_cancel₀ hc.ne').symm

/-- The real slice Haar measure of trace density one. -/
def realSliceTraceHaar : Measure σ.realSlice :=
  σ.exists_sliceHaar_traceDensity_one.choose

theorem realSliceTraceHaar_spec :
    σ.realSliceTraceHaar.IsHaarMeasure ∧ σ.HasSliceTraceDensity σ.realSliceTraceHaar 1 :=
  σ.exists_sliceHaar_traceDensity_one.choose_spec

set_option maxHeartbeats 850000 in
/-- Finite adelic products of the trace-normalized local measures, with common
convergence factors, give trace-compatible slice Haar measures. -/
theorem areTraceCompatible_of_localTraceProducts (hσ : σ.IsSecondKind)
    (a : Bˣ) (ha : σ (a : B) = a)
    {Λ : Subring B} (hΛ : σ.IsStableOrder Λ)
    {m : Measure σ.SlicePoints} {m' : Measure (σ.hermitianTwist a ha).SlicePoints}
    {μ : Measure σ.FiniteAdelicPoints} {μ' : Measure (σ.hermitianTwist a ha).FiniteAdelicPoints}
    {factor : V → ℝ≥0} {residue : ℝ≥0}
    (hμ : σ.IsCongruenceTamagawaFiniteProduct Λ σ.localSimilitudeTraceHaar factor residue μ)
    (hμ' : (σ.hermitianTwist a ha).IsCongruenceTamagawaFiniteProduct Λ
      (σ.hermitianTwist a ha).localSimilitudeTraceHaar factor residue μ')
    (hm : σ.IsSliceProductHaar σ.realSliceTraceHaar μ m)
    (hm' : (σ.hermitianTwist a ha).IsSliceProductHaar
      (σ.hermitianTwist a ha).realSliceTraceHaar μ' m') :
    AreTraceCompatible σ (σ.hermitianTwist a ha) m m' := by
  let τ := σ.hermitianTwist a ha
  have hf := σ.finiteTraceCompatible_hermitianTwist hσ a ha hΛ.fg hΛ.span
    (fun v => (σ.localSimilitudeTraceHaar_spec v).1)
    (fun v => (τ.localSimilitudeTraceHaar_spec v).1)
    σ.localLieTraceHaar_spec τ.localLieTraceHaar_spec hμ hμ'
    (fun v => ⟨1, (σ.localSimilitudeTraceHaar_spec v).2, (τ.localSimilitudeTraceHaar_spec v).2⟩)
  refine ⟨σ.realSliceTraceHaar, μ, τ.realSliceTraceHaar, μ', 1, hm, hm',
    σ.realSliceTraceHaar_spec.2, τ.realSliceTraceHaar_spec.2, Λ, hΛ, ?_⟩
  exact hf

end Langlands.Shimura.AlgebraInvolution
