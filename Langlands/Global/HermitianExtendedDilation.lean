import Langlands.Global.HermitianExtendedMeasure
import Langlands.Global.HermitianDilationBound

/-! # Bounds under normalized real dilation of an extended Hermitian space -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
local notation "E" => (ι → A)
variable (θ : AlgebraInvolution ℚ D) (c : ι → D)

local notation "p₀" => (planeBlockIndex θ ι + 2 * finrank ℝ θ.realSkew)
variable (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew) (dy : Measure (ℝ ⊗[ℚ] D)ˣ)
    (U : Set (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (m : rationalLevels θ → ℝ)

/-- Normalized dilation on the real coordinates. -/
def realPlaneDilation (t : ℝ) (φ : X → ℂ) (x : X) : ℂ :=
  t ^ p₀ • φ (t • x)

/-- The corresponding action at infinity leaves the finite coordinates fixed. -/
def adelicPlaneDilation (t : ℝ) (Φ : Z → ℂ) (x : Z) : ℂ :=
  t ^ p₀ • Φ (t • x.1,x.2)

/-- A finite-place compact constraint separates all nonzero rational levels
from the real origin, also after pulling back to the extended space. -/
theorem exists_plane_gap {S : Set F} (hS : IsCompact S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : rationalLevels θ), i ≠ 0 → finiteLevel θ i ∈ S →
      ∀ p : X, planeValueOver θ c ℝ p = realLevel θ i → δ ≤ ‖p‖ := by
  let : ProperSpace X := FiniteDimensional.proper ℝ X
  let K := planeValueOver θ c ℝ '' Metric.closedBall (0 : X) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image (planeValueOver_real_smooth θ c).continuous
  let T := {i : rationalLevels θ | i ≠ 0 ∧ realLevel θ i ∈ K ∧ finiteLevel θ i ∈ S}
  have hT : T.Finite := ((finite_rational_levels hK hS).preimage
    (Subtype.val_injective (p := fun i : D => i ∈ rationalLevels θ)).injOn).subset fun i hi => hi.2
  have hz : planeValueOver θ c ℝ 0 ∉ realLevel θ '' T := by
    rintro ⟨i, hi, he⟩
    apply hi.1
    apply realLevel_injective θ
    rw [he]
    simp [planeValueOver,extendedFramePair,diagonalPair, realLevel]
  have hn := ((hT.image (realLevel θ)).isClosed.isOpen_compl.preimage
    (planeValueOver_real_smooth θ c).continuous).mem_nhds (Set.mem_preimage.mpr hz)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun i hi hs p hp => ?_⟩
  by_contra! h
  have h1 := (lt_min_iff.mp h).2
  have hk : p ∈ Metric.closedBall (0 : X) 1 := by simpa [Metric.mem_closedBall] using h1.le
  have hb : p ∈ Metric.ball (0 : X) δ := by simpa [Metric.mem_ball] using (lt_min_iff.mp h).1
  exact hd hb ⟨i, ⟨hi, ⟨p, hk, hp⟩, hs⟩, hp.symm⟩

/-- Split off the homogeneous level-zero contribution. -/
theorem exists_realPlaneMeasureSum_decomposition (hc : ∀ i, θ (c i) = c i) (hU : IsCompact U)
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c Af x = finiteLevel θ i) :
    ∃ (r : ℝ≥0∞) (ρ : Measure X) (δ : ℝ), 0 < δ ∧ (∀ᵐ x ∂ρ, δ ≤ ‖x‖) ∧
      realPlaneMeasureSum θ c dx dw dy U ν m = r • realPlaneMeasure θ c dx dw dy 0 + ρ := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_plane_gap θ c
    (hU.image (continuous_planeValueOver θ c Af))
  let M := fun i => (ENNReal.ofReal (m i) * ν i U) • realPlaneMeasure θ c dx dw dy i
  let s : Finset (rationalLevels θ) := {0}
  refine ⟨ENNReal.ofReal (m 0) * ν 0 U,
    Measure.sum (fun i : ↥(s : Set (rationalLevels θ))ᶜ => M i), δ, hδ, ?_, ?_⟩
  · apply (Measure.ae_sum_iff' (measurableSet_le measurable_const measurable_norm)).mpr
    intro i
    by_cases hz : ν i U = 0
    · simp [M, hz]
    have hi : (i : rationalLevels θ) ≠ 0 := by simpa [s] using i.property
    have hs : finiteLevel θ i ∈ planeValueOver θ c Af '' U :=
      exists_mem_of_measure_ne_zero_of_ae hz (ae_restrict_of_ae (hν i))
    exact ae_smul_measure ((ae_realPlaneMeasure θ c dx dw dy hc i).mono fun p hp => h i hi hs p hp.1) _
  · have hh := Measure.sum_add_sum_compl (s : Set (rationalLevels θ)) M
    have hfirst : (Measure.sum fun i : ↥(s : Set (rationalLevels θ)) => M i) = M 0 := by
      exact (Measure.sum_coe_finset s M).trans (Finset.sum_singleton M 0)
    rw [hfirst] at hh
    exact hh.symm

variable [IsSimpleRing D] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

/-- The zero chart absorbs the entire normalization for `t ≥ 1`. -/
theorem integral_realPlaneMeasure_zero_bound (hθ : θ.IsSecondKind) (r : ℝ≥0∞)
    (φ : X → ℂ) (t : ℝ) (ht : 1 ≤ t)
    (hi : Integrable φ (r • realPlaneMeasure θ c dx dw dy 0))
    (hi' : Integrable (fun x => φ (t • x)) (r • realPlaneMeasure θ c dx dw dy 0)) :
    t ^ p₀ * ‖∫ x, φ (t • x) ∂r • realPlaneMeasure θ c dx dw dy 0‖ ≤
      ‖∫ x, φ x ∂r • realPlaneMeasure θ c dx dw dy 0‖ := by
  rw [integral_smul_measure, integral_smul_measure, norm_smul, norm_smul, mul_left_comm]
  rcases eq_or_ne r 0 with hz | hz
  · simp [hz]
  rcases eq_or_ne r ⊤ with hf | hf
  · simp [hf]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [integral_realPlaneMeasure θ c dx dw dy 0 ((integrable_smul_measure hz hf).mp hi'),
    integral_realPlaneMeasure θ c dx dw dy 0 ((integrable_smul_measure hz hf).mp hi)]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let u := Units.mk0 t ht0.ne'
  let d := finrank ℝ θ.realSkew
  let n := planeBlockIndex θ ι
  have hs := (θ.baseChange ℝ).hyperbolicChartIntegral_normalized (realPlaneBlock θ c)
    θ.realSkew.subtype dx dw dy (finrank_realPlaneBlock θ hθ) (d := d) rfl u ht0
    (realPlaneBlock_smul θ c t) (realLevel θ 0) (fun x y z => φ (x,y,z))
  rw [show (u : ℝ) ^ 2 • realLevel θ 0 = realLevel θ 0 by simp [realLevel]] at hs
  simp only [AlgebraInvolution.hyperbolicChartIntegral, integral_smul] at hs
  change t ^ n • (t ^ (n + 2 * d) • realPlaneIntegral θ c dx dw dy 0 (fun x => φ (t • x))) =
    realPlaneIntegral θ c dx dw dy 0 φ at hs
  rw [← hs, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg ht0.le _),
    Real.norm_of_nonneg (pow_nonneg ht0.le _)]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht)


private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace

/-- Absolute integrals satisfy the same bound as the complex integrals. -/
theorem realPlaneMeasureSum_dilation_norm_bound (hθ : θ.IsSecondKind)
    (hc : ∀ i, θ (c i) = c i) (hU : IsCompact U)
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c Af x = finiteLevel θ i)
    (hg : (realPlaneMeasureSum θ c dx dw dy U ν m).HasTemperateGrowth)
    (K : Set (SchwartzMap X ℂ)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ φ ∈ K, ∀ t : ℝ, 1 ≤ t →
      Integrable (fun x => ‖realPlaneDilation θ t φ x‖) (realPlaneMeasureSum θ c dx dw dy U ν m) ∧
      (∫ x, ‖realPlaneDilation θ t φ x‖ ∂realPlaneMeasureSum θ c dx dw dy U ν m) ≤ M := by
  obtain ⟨r, ρ, δ, hδ, hρ, he⟩ := exists_realPlaneMeasureSum_decomposition θ c dx dw dy U ν m hc hU hν
  rw [he] at hg ⊢
  obtain ⟨k, hk⟩ := hg.exists_integrable
  rw [integrable_add_measure] at hk
  let μ := r • realPlaneMeasure θ c dx dw dy 0
  let d := p₀
  let : μ.HasTemperateGrowth := ⟨k, hk.1⟩
  let : ρ.HasTemperateGrowth := ⟨k, hk.2⟩
  obtain ⟨M, hM⟩ := integral_dilation_bound μ K hK 0 zero_lt_one (by simp)
  obtain ⟨N, hN⟩ := integral_dilation_bound ρ K hK d (pow_pos hδ d)
    (hρ.mono fun x hx => pow_le_pow_left₀ hδ.le hx d)
  refine ⟨M + N, fun φ hφ t ht => ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have h₁ := (hM φ hφ t ht).1.norm
  have h₂ := (hN φ hφ t ht).1.norm
  simp only [realPlaneDilation, norm_smul, Real.norm_of_nonneg (pow_nonneg ht0 _)]
  refine ⟨(integrable_add_measure.mpr ⟨h₁, h₂⟩).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add_measure h₁ h₂, mul_add]
  refine add_le_add ?_ (hN φ hφ t ht).2
  have hi : Integrable φ μ := by simpa using (hM φ hφ 1 le_rfl).1
  have h := integral_realPlaneMeasure_zero_bound θ c dx dw dy hθ r (fun x => (‖φ x‖ : ℂ)) t ht
    hi.norm.ofReal h₁.ofReal
  simp only [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg
    (fun _ => norm_nonneg _))] at h
  exact h.trans (by simpa only [one_smul, pow_zero, one_mul] using (hM φ hφ 1 le_rfl).2)

/-- Uniform estimate for every adelic test dominated by a common finite box
and the absolute value of a member of a compact real Schwartz family. -/
theorem adelicPlaneDilation_bound (ξ : Measure (adelicPlaneSpace ι D))
    (he : planeBoxMeasure ξ U = realPlaneMeasureSum θ c dx dw dy U ν m) (hθ : θ.IsSecondKind)
    (hc : ∀ i, θ (c i) = c i) (hU : IsCompact U)
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c Af x = finiteLevel θ i)
    (hg : (realPlaneMeasureSum θ c dx dw dy U ν m).HasTemperateGrowth)
    (K : Set (SchwartzMap X ℂ)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ φ ∈ K, ∀ Φ : X × Xf → ℂ, (∀ p, ‖Φ p‖ ≤ ‖compactOpenPlaneTest U φ p‖) →
      ∀ t : ℝ, 1 ≤ t → ‖∫ p, adelicPlaneDilation θ t Φ p ∂ξ‖ ≤ M := by
  obtain ⟨M, hM⟩ := realPlaneMeasureSum_dilation_norm_bound θ c dx dw dy U ν m hθ hc hU hν hg K hK
  refine ⟨M, fun φ hφ Φ hΦ t ht => ?_⟩
  let V : Set (X × Xf) := Prod.snd ⁻¹' U
  let g := fun x => ‖realPlaneDilation θ t φ x‖
  have hV : MeasurableSet V := measurable_snd hU.measurableSet
  obtain ⟨hi, h⟩ := hM φ hφ t ht
  rw [← he, planeBoxMeasure] at hi h
  have hi' : Integrable (V.indicator (g ∘ Prod.fst)) ξ :=
    (integrable_indicator_iff hV).mpr (hi.comp_aemeasurable measurable_fst.aemeasurable)
  refine (norm_integral_le_of_norm_le hi' (Filter.Eventually.of_forall ?_)).trans ?_
  swap
  · rw [integral_indicator hV]
    rw [integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable] at h
    exact h
  · intro p
    have h₀ := hΦ (t • p.1, p.2)
    by_cases hp : p.2 ∈ U
    · rw [indicator_of_mem (show p ∈ V from hp)]
      rw [compactOpenPlaneTest, indicator_of_mem (show (t • p.1, p.2) ∈ Prod.snd ⁻¹' U from hp)] at h₀
      simp only [Function.comp_apply, g, realPlaneDilation, adelicPlaneDilation, norm_smul]
      exact mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)
    · rw [indicator_of_notMem (show p ∉ V from hp)]
      rw [compactOpenPlaneTest, indicator_of_notMem (show (t • p.1, p.2) ∉ Prod.snd ⁻¹' U from hp),
        norm_zero] at h₀
      simp only [adelicPlaneDilation, norm_smul, le_antisymm h₀ (norm_nonneg _), mul_zero, le_refl]

end Langlands.Global.WeilSiegel
