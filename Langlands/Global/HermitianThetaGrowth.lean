import Langlands.Global.HermitianAdelicModulation
import Langlands.Global.PhaseThetaGrowth

/-! # Temperate growth of Hermitian theta measures -/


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

local notation "Xf" => (Bf × Bf × Bf)

/-- The levels compatible with both parts of a box. -/
def frameBoxLevels (K : Set X) : Set (rationalLevels σ) :=
  {i | realLevel σ i ∈ realFrameValue σ a '' K ∧ finiteLevel σ i ∈ finiteFrameValue σ a '' frameBox L}

variable [Submodule.IsLattice ℚ L]

theorem finite_frameBoxLevels {K : Set X} (hK : IsCompact K) : (frameBoxLevels σ a L K).Finite := by
  have hr := hK.image (realFrameValue_smooth σ a).continuous
  have hf := (frameBox_compact_open L).1.image (continuous_finiteFrameValue σ a)
  exact (finite_rational_levels hr hf).preimage
    (Subtype.val_injective (p := fun i : B => i ∈ rationalLevels σ)).injOn

variable (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)

include hν in
/-- On a compact set an arbitrary change of finite nonnegative multiplicities
preserves finiteness relative to any positive constant multiplicity. -/
theorem frameMeasureSum_ne_top_of_const {c : ℝ} (hc : 0 < c) {K : Set X} (hK : IsCompact K)
    (h : frameMeasureSum σ a dx dw dy L ν (fun _ => c) K ≠ ⊤) :
    frameMeasureSum σ a dx dw dy L ν m K ≠ ⊤ := by
  classical
  let r := fun i => ν i (frameBox L) * frameMeasure σ a dx dw dy i K
  simp only [frameMeasureSum, Measure.sum_apply _ hK.measurableSet, Measure.smul_apply,
    smul_eq_mul, mul_assoc] at h ⊢
  have hr : ∀ i, r i ≠ ⊤ := by
    intro i he
    exact ENNReal.ne_top_of_tsum_ne_top h i
      (show ENNReal.ofReal c * r i = ⊤ by rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'])
  let S := (finite_frameBoxLevels σ a L hK).toFinset
  change (∑' i, ENNReal.ofReal (m i) * r i) ≠ ⊤
  rw [tsum_eq_sum (s := S)]
  · exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hr i)
  intro i hi
  suffices r i = 0 by rw [this, mul_zero]
  by_contra hn
  have hn₁ : ν i (frameBox L) ≠ 0 := left_ne_zero_of_mul hn
  have hn₂ : frameMeasure σ a dx dw dy i K ≠ 0 := right_ne_zero_of_mul hn
  apply hi
  rw [Set.Finite.mem_toFinset]
  exact ⟨exists_mem_of_measure_ne_zero_of_ae hn₂ (ae_restrict_of_ae
    ((ae_frameMeasure σ a dx dw dy i).mono fun _ h => h.1)),
    exists_mem_of_measure_ne_zero_of_ae hn₁ (ae_restrict_of_ae (hν i))⟩

variable {Y : Type*} [MeasurableSpace Y]

set_option maxHeartbeats 1200000 in
include hν in
theorem frameMeasureSum_hasTemperateGrowth_of_theta [∀ i, SFinite (ν i)]
    (Γ : AddSubgroup (X × Xf)) [Countable Γ] (η : Measure Y) [IsFiniteMeasure η]
    (T : Y → (X × Xf) ≃ᵐ (X × Xf))
    (hT : ∀ γ : Γ, Measurable fun y => T y γ)
    (hadd : ∀ᵐ y ∂η, ∀ γ δ : Γ, T y ((γ : X × Xf) - δ) = T y γ - T y δ)
    (he : puncturedThetaMeasure Γ η T = adelicFrameMeasure σ a dx dw dy ν m)
    {c : ℝ} (hc : 0 < c)
    (hg : (frameMeasureSum σ a dx dw dy L ν (fun _ => c)).HasTemperateGrowth) :
    (frameMeasureSum σ a dx dw dy L ν m).HasTemperateGrowth := by
  let : BorelSpace Bf := ⟨rfl⟩
  let : IsModuleTopology Af Bf := ⟨rfl⟩
  let : T2Space Af := t2Space_finiteAdeles ℚ
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  let : T2Space Bf := T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  have hbox : MeasurableSet (frameBox L) := by
    have hu := (RationalLattice.isCompact_isOpen_completedIntegralLattice L).2.measurableSet
    exact hu.prod (hu.prod hu)
  have hsub : ∀ x ∈ frameBox L, ∀ y ∈ frameBox L, x - y ∈ frameBox L := by
    let U := RationalLattice.completedIntegralLattice L
    intro x hx y hy
    exact ⟨U.sub_mem hx.1 hy.1, U.sub_mem hx.2.1 hy.2.1, U.sub_mem hx.2.2 hy.2.2⟩
  have hproj : thetaBoxMeasure Γ η T (frameBox L) = frameMeasureSum σ a dx dw dy L ν m := by
    rw [thetaBoxMeasure, he, map_restrict_adelicFrameMeasure]
  rw [← hproj]
  apply thetaBoxMeasure_hasTemperateGrowth Γ η T _ hbox hsub hT hadd
  rw [hproj]
  refine ne_top_of_le_ne_top (frameMeasureSum_ne_top_of_const σ a dx dw dy L ν m hν hc
    (isCompact_closedBall (0 : X) 2) ?_) (measure_mono Metric.ball_subset_closedBall)
  obtain ⟨k, hk⟩ := hg.exists_integrable
  refine ne_top_of_le_ne_top (hk.measure_ge_lt_top (by positivity : 0 < (1 + 2 : ℝ) ^ (-(k : ℝ)))).ne
    (measure_mono ?_)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right hx _) (by simp)

end Langlands.Global.WeilSiegel
