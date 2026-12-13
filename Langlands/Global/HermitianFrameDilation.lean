import Langlands.Global.HermitianFrameExpansion
import Langlands.Global.HermitianDilationBound

/-! # Large scalar dilations of the Hermitian frame measures -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

variable (a : rationalLevels σ)
variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ)

/-- A finite-place compact constraint separates all nonzero rational levels
from the real origin, also after pulling back to triples. -/
theorem exists_frame_gap {S : Set Bf} (hS : IsCompact S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : rationalLevels σ), i ≠ 0 → finiteLevel σ i ∈ S →
      ∀ p : X, realFrameValue σ a p = realLevel σ i → δ ≤ ‖p‖ := by
  let : ProperSpace X := FiniteDimensional.proper ℝ X
  let K := realFrameValue σ a '' Metric.closedBall (0 : X) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image (realFrameValue_smooth σ a).continuous
  let T := {i : rationalLevels σ | i ≠ 0 ∧ realLevel σ i ∈ K ∧ finiteLevel σ i ∈ S}
  have hT : T.Finite := ((finite_rational_levels hK hS).preimage
    (Subtype.val_injective (p := fun i : B => i ∈ rationalLevels σ)).injOn).subset fun i hi => hi.2
  have hz : realFrameValue σ a 0 ∉ realLevel σ '' T := by
    rintro ⟨i, hi, he⟩
    apply hi.1
    apply realLevel_injective σ
    rw [he]
    simp [realFrameValue, AlgebraInvolution.hyperbolicValue, realLineValue, realLevel]
  have hn := ((hT.image (realLevel σ)).isClosed.isOpen_compl.preimage
    (realFrameValue_smooth σ a).continuous).mem_nhds (Set.mem_preimage.mpr hz)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun i hi hs p hp => ?_⟩
  by_contra! h
  have h1 := (lt_min_iff.mp h).2
  have hk : p ∈ Metric.closedBall (0 : X) 1 := by simpa [Metric.mem_closedBall] using h1.le
  have hb : p ∈ Metric.ball (0 : X) δ := by simpa [Metric.mem_ball] using (lt_min_iff.mp h).1
  exact hd hb ⟨i, ⟨hi, ⟨p, hk, hp⟩, hs⟩, hp.symm⟩

/-- Split off the homogeneous level-zero contribution. -/
theorem exists_frameMeasureSum_decomposition [Submodule.IsLattice ℚ L]
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i) :
    ∃ (r : ℝ≥0∞) (ρ : Measure X) (δ : ℝ), 0 < δ ∧ (∀ᵐ x ∂ρ, δ ≤ ‖x‖) ∧
      frameMeasureSum σ a dx dw dy L ν m = r • frameMeasure σ a dx dw dy 0 + ρ := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_frame_gap σ a
    ((frameBox_compact_open L).1.image (continuous_finiteFrameValue σ a))
  let M := fun i => (ENNReal.ofReal (m i) * ν i (frameBox L)) • frameMeasure σ a dx dw dy i
  let s : Finset (rationalLevels σ) := {0}
  refine ⟨ENNReal.ofReal (m 0) * ν 0 (frameBox L),
    Measure.sum (fun i : ↥(s : Set (rationalLevels σ))ᶜ => M i), δ, hδ, ?_, ?_⟩
  · apply (Measure.ae_sum_iff' (measurableSet_le measurable_const measurable_norm)).mpr
    intro i
    by_cases hz : ν i (frameBox L) = 0
    · simp [M, hz]
    have hi : (i : rationalLevels σ) ≠ 0 := by simpa [s] using i.property
    have hs : finiteLevel σ i ∈ finiteFrameValue σ a '' frameBox L :=
      exists_mem_of_measure_ne_zero_of_ae hz (ae_restrict_of_ae (hν i))
    exact ae_smul_measure ((ae_frameMeasure σ a dx dw dy i).mono fun p hp => h i hi hs p hp.1) _
  · have hh := Measure.sum_add_sum_compl (s : Set (rationalLevels σ)) M
    have hfirst : (Measure.sum fun i : ↥(s : Set (rationalLevels σ)) => M i) = M 0 := by
      exact (Measure.sum_coe_finset s M).trans (Finset.sum_singleton M 0)
    rw [hfirst] at hh
    exact hh.symm

variable [IsSimpleRing B] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

/-- The zero chart absorbs the entire normalization for `t ≥ 1`. -/
theorem integral_frameMeasure_zero_bound (hσ : σ.IsSecondKind) (r : ℝ≥0∞)
    (φ : X → ℂ) (t : ℝ) (ht : 1 ≤ t)
    (hi : Integrable φ (r • frameMeasure σ a dx dw dy 0))
    (hi' : Integrable (fun x => φ (t • x)) (r • frameMeasure σ a dx dw dy 0)) :
    t ^ (3 * finrank ℝ σ.realSkew) * ‖∫ x, φ (t • x) ∂r • frameMeasure σ a dx dw dy 0‖ ≤
      ‖∫ x, φ x ∂r • frameMeasure σ a dx dw dy 0‖ := by
  rw [integral_smul_measure, integral_smul_measure, norm_smul, norm_smul, mul_left_comm]
  rcases eq_or_ne r 0 with hz | hz
  · simp [hz]
  rcases eq_or_ne r ⊤ with hf | hf
  · simp [hf]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [integral_frameMeasure σ a dx dw dy 0 ((integrable_smul_measure hz hf).mp hi'),
    integral_frameMeasure σ a dx dw dy 0 ((integrable_smul_measure hz hf).mp hi)]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let u := Units.mk0 t ht0.ne'
  let d := finrank ℝ σ.realSkew
  have hs := (σ.baseChange ℝ).hyperbolicChartIntegral_normalized (realLineValue σ a)
    σ.realSkew.subtype dx dw dy (finrank_real_eq_twice_skew σ hσ) (d := d) rfl u ht0
    (realLineValue_smul σ a t) (realLevel σ 0) (fun x y z => φ (x,y,z))
  rw [show (u : ℝ) ^ 2 • realLevel σ 0 = realLevel σ 0 by simp [realLevel],
    show d + 2 * d = 3 * d by omega] at hs
  simp only [AlgebraInvolution.hyperbolicChartIntegral, integral_smul] at hs
  change t ^ d • (t ^ (3 * d) • frameIntegral σ a dx dw dy 0 (fun x => φ (t • x))) =
    frameIntegral σ a dx dw dy 0 φ at hs
  rw [← hs, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg ht0.le _),
    Real.norm_of_nonneg (pow_nonneg ht0.le _)]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht)

/-- The box sum is bounded on normalized dilations of compact families
of Schwartz tests, provided it has temperate growth. -/
theorem frameMeasureSum_dilation_bound [Submodule.IsLattice ℚ L] (hσ : σ.IsSecondKind)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (hg : (frameMeasureSum σ a dx dw dy L ν m).HasTemperateGrowth)
    (K : Set (SchwartzMap X ℂ)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ φ ∈ K, ∀ t : ℝ, 1 ≤ t → t ^ (3 * finrank ℝ σ.realSkew) *
      ‖∫ x, φ (t • x) ∂frameMeasureSum σ a dx dw dy L ν m‖ ≤ M := by
  obtain ⟨r, ρ, δ, hδ, hρ, he⟩ := exists_frameMeasureSum_decomposition σ a dx dw dy L ν m hν
  rw [he] at hg ⊢
  obtain ⟨k, hk⟩ := hg.exists_integrable
  rw [integrable_add_measure] at hk
  let μ := r • frameMeasure σ a dx dw dy 0
  let : μ.HasTemperateGrowth := ⟨k, hk.1⟩
  let : ρ.HasTemperateGrowth := ⟨k, hk.2⟩
  obtain ⟨_, h⟩ := integral_dilation_bound μ K hK 0 zero_lt_one (by simp)
  apply integral_dilation_bound_add μ ρ K hK _ hδ hρ
  intro φ hφ t ht
  exact integral_frameMeasure_zero_bound σ a dx dw dy hσ r φ t ht
    (by simpa using (h φ hφ 1 le_rfl).1) (h φ hφ t ht).1

/-- Real dilation normalized by half the dimension of the space of triples. -/
def frameDilation (t : ℝ) (φ : X → ℂ) (x : X) : ℂ :=
  t ^ (3 * finrank ℝ σ.realSkew) • φ (t • x)

/-- The scalar estimate on a difference of two box sums. -/
theorem frameDiscrepancy_dilation_bound [Submodule.IsLattice ℚ L] (hσ : σ.IsSecondKind)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (m' : rationalLevels σ → ℝ)
    (hg : (frameMeasureSum σ a dx dw dy L ν m).HasTemperateGrowth)
    (hg' : (frameMeasureSum σ a dx dw dy L ν m').HasTemperateGrowth)
    (K : Set (SchwartzMap X ℂ)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ φ ∈ K, ∀ t : ℝ, 1 ≤ t → ‖frameDiscrepancy
      (frameMeasureSum σ a dx dw dy L ν m) (frameMeasureSum σ a dx dw dy L ν m')
      (frameDilation σ t φ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := frameMeasureSum_dilation_bound σ a dx dw dy L ν m hσ hν hg K hK
  obtain ⟨N, hN⟩ := frameMeasureSum_dilation_bound σ a dx dw dy L ν m' hσ hν hg' K hK
  refine ⟨M + N, fun φ hφ t ht => ?_⟩
  unfold frameDiscrepancy frameDilation
  rw [integral_smul, integral_smul]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans ht) _)]
  exact add_le_add (hM φ hφ t ht) (hN φ hφ t ht)

end Langlands.Global.WeilSiegel
