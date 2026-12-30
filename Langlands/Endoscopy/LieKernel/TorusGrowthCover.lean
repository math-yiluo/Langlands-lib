import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Haar integral bound by a finite cover in logarithmic coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.TorusGrowth

open MeasureTheory
open scoped ENNReal

variable {T : Type*} [Group T] {n : Type} [Fintype n]

private theorem same_interval {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| ≤ 1 := by
  have h₁ := Nat.floor_le ha
  have h₂ := Nat.lt_floor_add_one a
  rw [he] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le hb, Nat.lt_floor_add_one b]

omit [Fintype n] in
/-- Cover a set of coordinate diameter at most `2 R` by translates of a set
containing all differences with coordinate differences of size at most one.
No measurability of the coordinate map is required. -/
private theorem cover (l : T → n → ℝ) (U S : Set T) (R : ℝ)
    (hu : ∀ t s, (∀ i, |l t i - l s i| ≤ 1) → s⁻¹ * t ∈ U)
    (hs : ∀ t ∈ S, ∀ s ∈ S, ∀ i, l t i - l s i ≤ 2 * R) :
    ∃ a : (n → Fin (⌊4 * R⌋₊ + 1)) → T, S ⊆ ⋃ j, (fun t => (a j)⁻¹ * t) ⁻¹' U := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨o, ho⟩ := h
    let : Nonempty S := ⟨⟨o, ho⟩⟩
    let v (t : S) (i : n) := l t.val i - l o i + 2 * R
    have hv (t : S) (i : n) : 0 ≤ v t i := by
      unfold v
      linarith [hs o ho t.val t.property i]
    let j (t : S) (i : n) : Fin (⌊4 * R⌋₊ + 1) :=
      ⟨⌊v t i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by
        unfold v
        linarith [hs t.val t.property o ho i]))⟩
    refine ⟨fun k => (Function.invFun j k).val, fun t ht => Set.mem_iUnion.mpr ?_⟩
    let x : S := ⟨t, ht⟩
    refine ⟨j x, hu t (Function.invFun j (j x)).val ?_⟩
    intro i
    have he : j (Function.invFun j (j x)) = j x := Function.invFun_eq ⟨x, rfl⟩
    have hbox := same_interval (hv x i) (hv (Function.invFun j (j x)) i)
      (congrArg Fin.val (congrFun he.symm i))
    dsimp only [v] at hbox
    rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] at hbox
    exact hbox
  · exact ⟨fun _ => 1, fun t ht => (h ⟨t, ht⟩).elim⟩

variable [MeasurableSpace T] [MeasurableMul T]

/-- In dimension `d` the number of translates is at most `(5R)^d` for `R ≥ 1`.
The norm bound on the integrand contributes one further power of `R`. -/
theorem integral_bound (μ : Measure T) [μ.IsMulLeftInvariant] (l : T → n → ℝ) (U : Set T)
    (hU : μ U < ∞) (hu : ∀ t s, (∀ i, |l t i - l s i| ≤ 1) → s⁻¹ * t ∈ U)
    (R : ℝ) (hR : 1 ≤ R) (w : T → ℂ) (hw : ∀ t, ‖w t‖ ≤ R)
    (hs : ∀ t, w t ≠ 0 → ∀ s, w s ≠ 0 → ∀ i, l t i - l s i ≤ 2 * R) :
    ‖∫ t, w t ∂μ‖ ≤ (5 ^ Fintype.card n * μ.real U) * R ^ (Fintype.card n + 1) := by
  classical
  obtain ⟨a, ha⟩ := cover l U (Function.support w) R hu hs
  let I := n → Fin (⌊4 * R⌋₊ + 1)
  let V (j : I) := (fun t => (a j)⁻¹ * t) ⁻¹' U
  have hv (j : I) : μ (V j) = μ U := measure_preimage_mul μ _ _
  have hf : μ (⋃ j, V j) < ∞ := by
    refine (measure_iUnion_fintype_le μ V).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun j _ => (hv j).symm ▸ hU
  have hm : μ.real (⋃ j, V j) ≤ (5 * R) ^ Fintype.card n * μ.real U := by
    refine (measureReal_iUnion_fintype_le V).trans ?_
    have he (j : I) : μ.real (V j) = μ.real U := congrArg ENNReal.toReal (hv j)
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.floor_le (show 0 ≤ 4 * R by linarith)]
  have he : (∫ t in ⋃ j, V j, w t ∂μ) = ∫ t, w t ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      Classical.byContradiction fun h => ht (ha h)
  rw [← he]
  refine (norm_setIntegral_le_of_norm_le_const hf fun t _ => hw t).trans ?_
  refine (mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ R)).trans_eq ?_
  rw [mul_pow, pow_succ]
  ring

end Langlands.Endoscopy.LieKernel.TorusGrowth
