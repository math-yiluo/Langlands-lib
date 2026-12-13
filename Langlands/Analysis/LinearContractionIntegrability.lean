import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Integrability by contraction of annuli -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace Langlands.Analysis

/-- The outer annulus of a set mapped into itself by a contraction. -/
def contractionAnnulus {E : Type*} (A : E → E) (K : Set E) : Set E :=
  K \ A '' K

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 1500000 in
/-- A scaling bound whose factor times the Jacobian is less than one
allows the annular integrals to be summed at the contraction point. -/
theorem lintegral_lt_top_of_contractionAnnulus
    (A : E ≃L[ℝ] E) {K : Set E} (hK : IsCompact K) (hAK : A '' K ⊆ K)
    (hcore : (⋂ n : ℕ, (A^[n]) '' K) ⊆ {0})
    {f : E → ℝ≥0∞} (hf : Measurable f) (hzero : f 0 < ∞) {b : ℝ≥0∞}
    (hscale : ∀ x ∈ K, f (A x) ≤ b * f x)
    (hJac : ENNReal.ofReal |A.toContinuousLinearMap.det| * b < 1)
    (hann : (∫⁻ x in contractionAnnulus A K, f x ∂μ) < ∞) :
    (∫⁻ x in K, f x ∂μ) < ∞ := by
  let B (n : ℕ) := (A^[n]) '' K
  have hB₀ : B 0 = K := image_id K
  have hB (n : ℕ) : B (n + 1) = A '' B n := by
    simp only [B, Function.iterate_succ', image_comp]
  have hBK (n : ℕ) : B n ⊆ K := by
    induction n with
    | zero => exact hB₀.le
    | succ n ih => exact (hB n).le.trans ((image_mono ih).trans hAK)
  have hBc (n : ℕ) : IsCompact (B n) := hK.image (A.continuous.iterate n)
  let N (n : ℕ) := B n \ B (n + 1)
  have hN (n : ℕ) : N (n + 1) = A '' N n := by
    change (B (n + 1) \ B (n + 1 + 1)) = A '' (B n \ B (n + 1))
    rw [Set.image_sdiff A.injective, ← hB n, ← hB (n + 1)]
  have hN₀ : N 0 = contractionAnnulus A K := by
    change B 0 \ B (0 + 1) = K \ A '' K
    rw [hB 0, hB₀]
  have hCover : K ⊆ {0} ∪ ⋃ n : ℕ, N n := by
    intro x hx
    by_cases h0 : x ∈ ({0} : Set E)
    · exact Or.inl h0
    · right
      by_contra hn
      have hAll (n : ℕ) : x ∈ B n := by
        induction n with
        | zero => exact hB₀.symm ▸ hx
        | succ n ih =>
          by_contra hnext
          exact hn (mem_iUnion.mpr ⟨n, ih, hnext⟩)
      exact h0 (hcore (mem_iInter.mpr hAll))
  let q := ENNReal.ofReal |A.toContinuousLinearMap.det| * b
  let L := ∫⁻ x in contractionAnnulus A K, f x ∂μ
  have hInt (n : ℕ) : (∫⁻ x in N n, f x ∂μ) ≤ q ^ n * L := by
    induction n with
    | zero => rw [hN₀, pow_zero, one_mul]
    | succ n ih =>
      have hNm : MeasurableSet (N n) := (hBc n).measurableSet.diff (hBc (n + 1)).measurableSet
      have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hNm
        (fun x _ => A.toContinuousLinearMap.hasFDerivWithinAt (x := x)) A.injective.injOn f
      rw [hN n]
      calc
        (∫⁻ x in A '' N n, f x ∂μ) =
            ∫⁻ x in N n, ENNReal.ofReal |A.toContinuousLinearMap.det| * f (A x) ∂μ := hchange
        _ ≤ ∫⁻ x in N n, q * f x ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hNm] with x hx
          rw [show q = ENNReal.ofReal |A.toContinuousLinearMap.det| * b from rfl, mul_assoc]
          gcongr
          exact hscale x (hBK n hx.1)
        _ = q * ∫⁻ x in N n, f x ∂μ := lintegral_const_mul q hf
        _ ≤ q * (q ^ n * L) := by gcongr
        _ = q ^ (n + 1) * L := (mul_assoc q (q ^ n) L).symm.trans
          (congrArg (· * L) (pow_succ' q n).symm)
  have hsum : (∑' n : ℕ, ∫⁻ x in N n, f x ∂μ) < ∞ := by
    apply (ENNReal.tsum_le_tsum hInt).trans_lt
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr hJac) hann
  have hpt : (∫⁻ x in ({0} : Set E), f x ∂μ) < ∞ := by
    rw [lintegral_singleton]
    exact ENNReal.mul_lt_top hzero isCompact_singleton.measure_lt_top
  calc
    (∫⁻ x in K, f x ∂μ) ≤ ∫⁻ x in ({0} : Set E) ∪ ⋃ n : ℕ, N n, f x ∂μ :=
      lintegral_mono_set hCover
    _ ≤ (∫⁻ x in ({0} : Set E), f x ∂μ) + (∫⁻ x in ⋃ n : ℕ, N n, f x ∂μ) :=
      lintegral_union_le f _ _
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hpt, (lintegral_iUnion_le N f).trans_lt hsum⟩

/-- Integrability of a measurable real function on the initial annulus
extends to the closed contraction region under the norm scaling bound. -/
theorem integrableOn_of_contractionAnnulus
    (A : E ≃L[ℝ] E) {K : Set E} (hK : IsCompact K) (hAK : A '' K ⊆ K)
    (hcore : (⋂ n : ℕ, (A^[n]) '' K) ⊆ {0})
    {f : E → ℝ} (hf : Measurable f) {b : ℝ≥0∞}
    (hscale : ∀ x ∈ K, ‖f (A x)‖ₑ ≤ b * ‖f x‖ₑ)
    (hJac : ENNReal.ofReal |A.toContinuousLinearMap.det| * b < 1)
    (hann : IntegrableOn f (contractionAnnulus A K) μ) :
    IntegrableOn f K μ :=
  ⟨hf.stronglyMeasurable.aestronglyMeasurable,
    lintegral_lt_top_of_contractionAnnulus μ A hK hAK hcore hf.enorm (by finiteness)
      hscale hJac hann.2⟩

/-- On a closed ball, an operator-norm contraction and the Jacobian
bound extend local integrability from the punctured ball to the center. -/
theorem integrableOn_closedBall_of_linear_contraction
    (A : E ≃L[ℝ] E) (hA : ‖A.toContinuousLinearMap‖ < 1)
    {r : ℝ} (hr : 0 < r) {f : E → ℝ} (hf : Measurable f) {b : ℝ≥0∞}
    (hscale : ∀ x ∈ Metric.closedBall (0 : E) r, ‖f (A x)‖ₑ ≤ b * ‖f x‖ₑ)
    (hJac : ENNReal.ofReal |A.toContinuousLinearMap.det| * b < 1)
    (hOff : LocallyIntegrableOn f (Metric.closedBall (0 : E) r \ {0}) μ) :
    IntegrableOn f (Metric.closedBall (0 : E) r) μ := by
  let K := Metric.closedBall (0 : E) r
  have hK : IsCompact K := isCompact_closedBall _ _
  let q := ‖A.toContinuousLinearMap‖
  have hq : 0 ≤ q := norm_nonneg _
  have hnorm (y : E) : ‖A y‖ ≤ q * ‖y‖ := A.toContinuousLinearMap.le_opNorm y
  have hAK : A '' K ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := mem_closedBall_zero_iff.mp hy
    exact mem_closedBall_zero_iff.mpr ((hnorm y).trans
      ((mul_le_mul_of_nonneg_left hy' hq).trans (mul_le_of_le_one_left hr.le hA.le)))
  have hpow (n : ℕ) (y : E) : ‖(A^[n]) y‖ ≤ q ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hnorm _).trans (mul_le_mul_of_nonneg_left ih hq)
  have hcore : (⋂ n : ℕ, (A^[n]) '' K) ⊆ {0} := by
    intro x hx
    have hbound (n : ℕ) : ‖x‖ ≤ q ^ n * r := by
      obtain ⟨y, hy, rfl⟩ := mem_iInter.mp hx n
      exact (hpow n y).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp hy) (pow_nonneg hq n))
    have hlim : Tendsto (fun n : ℕ => q ^ n * r) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hA).mul_const r
    exact mem_singleton_iff.mpr (norm_eq_zero.mp
      (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) (norm_nonneg _)))
  let O := A '' Metric.ball (0 : E) r
  have hO : IsOpen O := A.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hO₀ : (0 : E) ∈ O := ⟨0, Metric.mem_ball_self hr, A.map_zero⟩
  have hKO : IsCompact (K \ O) := hK.diff hO
  have hKO' : K \ O ⊆ K \ {0} := by
    rintro x ⟨hx, hxO⟩
    exact ⟨hx, fun h => hxO (mem_singleton_iff.mp h ▸ hO₀)⟩
  have hN : contractionAnnulus A K ⊆ K \ O :=
    fun _ hx => ⟨hx.1, fun h => hx.2 (image_mono Metric.ball_subset_closedBall h)⟩
  exact integrableOn_of_contractionAnnulus μ A hK hAK hcore hf hscale hJac
    ((hOff.integrableOn_compact_subset hKO' hKO).mono_set hN)

end Langlands.Analysis
