import Langlands.Stabilization.Local.SL2Shell
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Computing the hyperspecial weighted shell over ℚ₃ -/

noncomputable section
open scoped MatrixGroups
open MeasureTheory Metric TopologicalSpace Classical Matrix.SpecialLinearGroup

namespace Langlands.Stabilization.Local.SL2Check
open HarmonicAnalysis Endoscopy.EllipticSL2
attribute [local instance] intsMeasurable intsBorel

private theorem two_norm : ‖(2 : ℚ_[3])‖ = 1 := by
  simpa using (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide)

private theorem gap_norm : ‖gap‖ = 1 / 3 := by
  have e : gap = 3 / 2 := by
    change (2 : ℚ_[3]) - (2 : ℚ_[3])⁻¹ = _
    norm_num
  rw [e, norm_div, two_norm, div_one]
  simpa [one_div] using Padic.norm_p (p := 3)

private theorem gap_ne : gap ≠ 0 := norm_ne_zero_iff.mp (by rw [gap_norm]; norm_num)

private theorem compact_open : IsCompact K ∧ IsClopen K := by
  have h : K = (fun g : G => g.val) ⁻¹' (closedBall (0 : ℚ_[3]) 1).matrix := by
    ext g
    change (∀ i j, ‖g.val i j‖ ≤ 1) ↔ ∀ i j, g.val i j ∈ closedBall (0 : ℚ_[3]) 1
    simp [Metric.mem_closedBall]
  rw [h]
  have he := isClosedEmbedding_val (n := Fin 2) (R := ℚ_[3])
  have hc := he.isProperMap.isCompact_preimage (isCompact_closedBall (0 : ℚ_[3]) 1).matrix
  exact ⟨hc, hc.isClosed,
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).isOpen.matrix.preimage he.continuous⟩

private theorem mul_mem {a b : G} (ha : a ∈ K) (hb : b ∈ K) : a * b ∈ K := by
  intro i j
  change ‖(a.val * b.val) i j‖ ≤ 1
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (Padic.nonarchimedean _ _).trans
  apply max_le <;> rw [norm_mul] <;>
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb _ _)).trans (ha _ _)

private theorem inv_mem {a : G} (ha : a ∈ K) : a⁻¹ ∈ K := by
  rw [SL2_inv_expl]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ha 0 0, ha 0 1, ha 1 0, ha 1 1]

private theorem bi_invariant (k : G) (hk : k ∈ K) (g : G) :
    spherical (k * g) = spherical g ∧ spherical (g * k) = spherical g := by
  have hl : k * g ∈ K ↔ g ∈ K := ⟨fun h => by simpa using mul_mem (inv_mem hk) h, mul_mem hk⟩
  have hr : g * k ∈ K ↔ g ∈ K := ⟨fun h => by simpa using mul_mem h (inv_mem hk),
    fun h => mul_mem h hk⟩
  simp [spherical, Set.indicator, hl, hr]

private theorem opposite (x : ℚ_[3]) : ∃ b : G, b.val 0 1 = 0 ∧ ‖b.val 0 0‖ = max 1 ‖x‖ ∧
    ∃ k ∈ K, upper x = b * k := by
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · refine ⟨1, by simp, by simp [max_eq_left hx], upper x, ?_, (one_mul _).symm⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upper, hx]
  have hn : x ≠ 0 := norm_pos_iff.mp (by linarith)
  let b : G := ⟨!![x,0;1,x⁻¹], by simp [Matrix.det_fin_two, hn]⟩
  let k : G := ⟨!![x⁻¹,1;-1,0], by simp [Matrix.det_fin_two]⟩
  refine ⟨b, rfl, (max_eq_right hx.le).symm, k, ?_, ?_⟩
  · have h : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
    intro i j
    fin_cases i <;> fin_cases j <;> simp [k, h]
  · apply Subtype.ext
    change (upper x).val = b.val * k.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper, b, k, Matrix.mul_apply, Fin.sum_univ_two, hn]

private theorem slice_mem (y : ℚ_[3]) : slice y ∈ K ↔ ‖y‖ ≤ 1 := by
  have e : (slice y).val = !![(2 : ℚ_[3]),y;0,2⁻¹] := by
    have h : 2 * (y / gap) + -(y / gap) * (2 : ℚ_[3])⁻¹ = y := by
      rw [neg_mul, ← sub_eq_add_neg, mul_comm (y / gap), ← sub_mul]
      exact mul_div_cancel₀ y gap_ne
    unfold slice
    rw [SL2_inv_expl]
    change ((!![1, -(y / gap);0, 1] : Matrix (Fin 2) (Fin 2) ℚ_[3]) *
      !![2,0;0,2⁻¹] * !![1,y / gap;0,1]) = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination h
  change (∀ i j, ‖(slice y).val i j‖ ≤ 1) ↔ _
  rw [e]
  constructor
  · exact fun h => h 0 1
  · intro h i j
    fin_cases i <;> fin_cases j <;> simp [two_norm, h]

private theorem shell_length (y : ℤ_[3]) :
    weight (y / gap) = if PadicInt.toZMod y = 0 then 0 else 1 := by
  have e : PadicInt.toZMod y = 0 ↔ ‖y‖ < 1 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]
  rw [weight, norm_div, PadicInt.norm_coe, gap_norm]
  simp only [e]
  split_ifs with h
  · have h' := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one y 0).mp (by simpa using h)
    have hl : ‖y‖ ≤ 1 / 3 := by norm_num [one_div] at h' ⊢; exact h'
    rw [max_eq_left ((div_le_one (by norm_num : (0 : ℝ) < 1 / 3)).mpr hl)]
    simp
  · rw [le_antisymm (PadicInt.norm_le_one y) (le_of_not_gt h)]
    have hn : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
    norm_num [max_eq_right (by norm_num : (1 : ℝ) ≤ 3), hn]

private theorem integral_length : weighted = 2 / 3 := by
  let f : ℤ_[3] → ℂ := fun y => weight (y / gap)
  have hf : Continuous f := by
    simp only [f, weight, norm_div, PadicInt.norm_coe]
    exact Complex.continuous_ofReal.comp (((continuous_const.max
      (continuous_norm.div_const ‖gap‖)).log (fun _ => (lt_of_lt_of_le zero_lt_one
        (le_max_left _ _)).ne')).div_const _)
  have : dy.IsAddLeftInvariant := by unfold dy; infer_instance
  have : IsProbabilityMeasure dy := by
    constructor
    exact Measure.addHaarMeasure_self (K₀ := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩)
  have hi (a : ℤ_[3]) : Integrable (fun y => f (a + y)) dy :=
    (hf.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0 : Integrable f dy := by simpa using hi 0
  have hsum : (fun y => f y + f (1 + y) + f (2 + y)) = fun _ => (2 : ℂ) := by
    funext y
    simp only [f, shell_length, map_add, map_one, map_ofNat]
    generalize PadicInt.toZMod y = z
    have : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
    rcases this z with rfl | rfl | rfl <;> simp +decide <;> norm_num
  have hs := congrArg (fun g : ℤ_[3] → ℂ => ∫ y, g y ∂dy) hsum
  have h01 : Integrable (fun y => f y + f (1 + y)) dy := h0.add (hi 1)
  rw [integral_add h01 (hi 2), integral_add h0 (hi 1),
    integral_add_left_eq_self, integral_add_left_eq_self, integral_const] at hs
  simp only [probReal_univ, one_smul] at hs
  have e : weighted = ∫ y, f y ∂dy := by
    apply integral_congr_ae
    filter_upwards with y
    have hym := (slice_mem y).mpr (by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one y)
    simp [spherical, Set.indicator_of_mem hym, f]
  rw [e]
  linear_combination hs / 3

theorem shell : ShellStatement := by
  obtain ⟨hc, ho⟩ := compact_open
  refine ⟨gap_ne, gap_norm, hc, ho, ?_, bi_invariant, opposite, slice_mem, shell_length,
    integral_length⟩
  exact ⟨⟨spherical, (LocallyConstant.charFn ℂ ho).isLocallyConstant,
    HasCompactSupport.intro hc fun _ hx => Set.indicator_of_notMem hx _⟩, rfl⟩

end Langlands.Stabilization.Local.SL2Check
