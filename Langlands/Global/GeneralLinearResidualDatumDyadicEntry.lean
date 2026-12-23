import Langlands.Global.GeneralLinearResidualDatumDyadicMass
import Langlands.Global.GeneralLinearResidualDyadicGram
import Langlands.Global.GeneralLinearResidualDatumGapGrowth

/-! # Two translation times on a family of regular planes -/
noncomputable section
open Langlands.Analysis MeasureTheory NumberField Set Filter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {k : Fin b} {p : ℝ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

/-- The earlier time pays at most one unit of growth, and the extra
translation of the first packet contributes no growth. -/
def IsDyadicProfile (r : Y) (k : Fin b) (p : ℝ) : Prop :=
  p * r k ≤ 0 ∧ ∀ i, p * (r k - r i) ≤ 1

private theorem dyadic_exp_le {r : Fin b → ℝ} (hr : IsDyadicProfile r k p)
    (i : Fin b) {T u t : ℝ} (hT : 1 ≤ T) (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ T) :
    -((1 + T⁻¹) * r k) * (-p * t) + -((1 + T⁻¹) * r i) * (p * u) ≤ 1 + u := by
  have hT' : 0 < T := one_pos.trans_le hT
  calc
    _ = (1 + T⁻¹) * (p * r k) * (t - u) + (1 + T⁻¹) * (p * (r k - r i)) * u := by ring
    _ ≤ 0 + (1 + T⁻¹) * 1 * u := add_le_add
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr.1)
        (sub_nonneg.mpr hut))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr.2 i) (by positivity)) hu)
    _ ≤ 1 + u := by
      have h := mul_le_mul_of_nonneg_left (hut.trans ht) (inv_nonneg.mpr hT'.le)
      rw [inv_mul_cancel₀ hT'.ne'] at h
      linarith

private theorem dyadic_test_norm (τ : W) (z : Y) (s : Z) (k : Fin b) (p u t : ℝ) :
    ‖weylHeightTest τ (heightStep k (-p * t)) (heightStep k (-p * u) + z) s‖ =
      ‖heightShiftCharacter (-z) (s ∘ τ)‖ * Real.exp (-(s k).re * (-p * t) + -(s (τ k)).re * (p * u)) := by
  have hn : -(heightStep k (-p * u)) = heightStep k (p * u) := by
    funext i
    by_cases hi : i = k <;> simp [heightStep, hi]
  simp only [weylHeightTest, neg_add, hn, heightShiftCharacter_add, Pi.mul_apply, norm_mul,
    norm_heightShiftCharacter_heightStep, Function.comp_apply, Real.exp_add]
  ring

namespace HeightIntervalChart
variable {D : HeightIntervalChart b} {x : ℕ → D.Centre} {r : Fin b → ℝ}
  {K : ℕ → IntervalCentreEuclideanSpace D.m D.d → ℂ}

theorem HasDyadicMass.entry_bound (H : D.HasDyadicMass K) (hr : IsDyadicProfile r k p)
    (hx : ∀ n i, D.realSlots (x n) i = (1 + ((2 : ℝ) ^ n)⁻¹) * r i) (τ : W) (z : Y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ∀ u t : ℝ, 0 ≤ u → u ≤ t → t ≤ 2 ^ n →
      ‖D.planeEntry (x n) τ (K n) (heightStep k (-p * t)) (heightStep k (-p * u) + z)‖ ≤
        M * (n : ℝ) ^ (D.k - 1) * Real.exp u := by
  let s := fun a : ℝ => fun i => ((a * r i : ℝ) : ℂ)
  let c := fun a : ℝ => heightShiftCharacter (-z) (s a ∘ τ)
  have hc : Continuous c := by unfold c s heightShiftCharacter; simp only [Function.comp_apply]; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  have hb := (norm_nonneg _).trans (hB 1 (by constructor <;> norm_num))
  obtain ⟨A,ha,hA⟩ := H
  refine ⟨A * B * Real.exp 1, by positivity, fun n hn u t hu hut ht => ?_⟩
  let T := (2 : ℝ) ^ n
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT' : 0 < T := one_pos.trans_le hT
  have hmem : 1 + T⁻¹ ∈ Icc (1 : ℝ) 2 :=
    ⟨by simp; positivity, by linarith [inv_le_one_of_one_le₀ hT]⟩
  let w := weylHeightTest τ (heightStep k (-p * t)) (heightStep k (-p * u) + z)
  have he (v) : ‖K n v * w (D.planeParameter (x n) v)‖ = ‖K n v‖ * ‖w (s (1 + T⁻¹))‖ := by
    rw [norm_mul]
    congr 1
    apply norm_weylHeightTest_eq
    intro i
    rw [planeParameter_re_realSlots, hx, show (s (1 + T⁻¹) i).re = _ from Complex.ofReal_re _]
  have hw : ‖w (s (1 + T⁻¹))‖ ≤ B * Real.exp (1 + u) := by
    unfold w
    rw [dyadic_test_norm]
    apply mul_le_mul (hB _ hmem) _ (Real.exp_pos _).le hb
    apply Real.exp_le_exp.mpr
    simp only [s, Complex.ofReal_re]
    exact dyadic_exp_le hr (τ k) hT hu hut ht
  rw [planeEntry, Complex.norm_conj]
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ v, ‖K n v * w (D.planeParameter (x n) v)‖) ≤ _
  simp only [he, integral_mul_const]
  refine (mul_le_mul (hA n hn).2 hw (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.exp_add]
  ring

end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {hb : 0 < b} {C : DatumGramContour F a d hd}
    {g : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ}
    {y r : DatumCentreSpace d} {I : Finset (Fin b × Fin b)}
local notation "D₀" => datumSingletonChart d hb

theorem HasPoleSegments.mem_dyadicGram
    (H : C.HasPoleSegments g (D := D₀) (fun T : ℝ => (1 + T⁻¹) • r) y I)
    (hc : C.HasCorootChart) (hb' : 1 < b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hr : IsDyadicProfile r.val k p) (hI : ∀ q ∈ I, 1 ≤ r.val q.1 - r.val q.2)
    (hfar : ∀ q ∈ I, q.1 ≠ k → 2 ≤ r.val q.1 - r.val q.2) :
    (D₀).groupedEntry y (C.blockSum hc f g) ∈ dyadicGram k p (b - 1) := by
  intro z
  let D := D₀
  let x := fun n : ℕ => (1 + ((2 : ℝ) ^ n)⁻¹) • r
  let K := fun i n => C.weightedPlaneKernel i D f (x n) (fun v => g i (D.planeParameter (x n) v))
  have hx (n : ℕ) (i : Fin b) : D.realSlots (x n) i = (1 + ((2 : ℝ) ^ n)⁻¹) * r.val i := by
    rw [singleton_realSlots]; rfl
  have hm (i) : D.HasDyadicMass (K i) := H.dyadicMass hb' hf hs k hI hfar i
  choose M hM h using fun i => (hm i).entry_bound hr hx (C.weylOrder hc i) z
  refine ⟨∑ i, M i, Finset.sum_nonneg (fun i _ => hM i), fun n hn u t hu hut ht => ?_⟩
  have he : D.groupedEntry y (C.blockSum hc f g) = ∑ i, D.planeEntry (x n) (C.weylOrder hc i) (K i n) := by
    rw [(H.1 ((2 : ℝ) ^ n) (one_le_pow₀ (by norm_num))).entry_eq hc
      (HeightIntervalChart.datumSingletonChart_matches d hb) hf hs]
    exact D.groupedPlanePairing_eq_sum Finset.univ (x n) (C.weylOrder hc) (fun i => K i n)
      (fun i _ => (hm i).choose_spec.2 n hn |>.1)
      (G := fun u v w => C.blockSum hc f g u v (D.planeParameter (x n) w))
      (fun _ _ => Eventually.of_forall fun _ => rfl)
  rw [he, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i n hn u t hu hut ht)

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
