import Langlands.Global.GeneralLinearResidualIntervalHeightBound

/-! # Integrable kernels in an interval Gram expansion -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis
open scoped ComplexConjugate InnerProductSpace
namespace Langlands.Global.GeneralLinearResidual

variable {r : ℕ}
local notation "V" => (Fin r → ℝ)

/-- A second assignment of the same interval slots to the blocks. -/
def HeightIntervalChart.reorder (C : HeightIntervalChart r) (e : Equiv.Perm (Fin r)) :
    HeightIntervalChart r := { C with slots := e.trans C.slots }

/-- One term of a Gram expansion, with two orderings on a common centre space. -/
structure IntervalGramTerm (r : ℕ) where
  C : HeightIntervalChart r
  e : Equiv.Perm (Fin r)
  K : C.Centre → ℂ
  hK : Integrable K Measure.addHaar

namespace IntervalGramTerm

variable (T : IntervalGramTerm r)

/-- The nonnegative weight used on both copies of the chart. -/
def weight : Measure T.C.Centre :=
  Measure.addHaar.withDensity (fun x => ENNReal.ofReal ‖T.K x‖)

theorem weight_finite : IsFiniteMeasure T.weight :=
  isFiniteMeasure_withDensity_ofReal T.hK.norm.hasFiniteIntegral

theorem weight_ac : T.weight ≪ Measure.addHaar := withDensity_absolutelyContinuous _ _

/-- Contribution of one kernel to a pair of height translates. -/
def entry (y t : V) : ℂ :=
  ∫ x, T.K x * (conj (heightShiftCharacter y (T.C.parameter x)) *
    heightShiftCharacter t ((T.C.reorder T.e).parameter x)) ∂Measure.addHaar

private theorem char_norm (C : HeightIntervalChart r) (y : V) (x : C.Centre) :
    ‖heightShiftCharacter y (C.parameter x)‖ = ‖heightShiftCharacter y (C.parameter 0)‖ := by
  simp only [heightShiftCharacter, Complex.norm_exp, Complex.neg_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, HeightIntervalChart.parameter]

private theorem entry_integrable (y t : V) : Integrable (fun x =>
    T.K x * (conj (heightShiftCharacter y (T.C.parameter x)) *
      heightShiftCharacter t ((T.C.reorder T.e).parameter x))) Measure.addHaar := by
  apply T.hK.mul_bdd (c := ‖heightShiftCharacter y (T.C.parameter 0)‖ *
    ‖heightShiftCharacter t ((T.C.reorder T.e).parameter 0)‖)
  · apply Continuous.aestronglyMeasurable
    have hc (z : V) : Continuous (heightShiftCharacter z) := by unfold heightShiftCharacter; fun_prop
    exact ((hc y).comp T.C.continuous_parameter).star.mul
      ((hc t).comp (T.C.reorder T.e).continuous_parameter)
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, RCLike.norm_conj, char_norm T.C y x, char_norm (T.C.reorder T.e) t x]

private theorem sum_entry (I : Finset V) (c : V → ℂ) :
    ∑ y ∈ I, ∑ t ∈ I, conj (c y) * (c t * T.entry y t) =
      ∫ x, T.K x * (conj (heightTranslateSum I c (T.C.parameter x)) *
        heightTranslateSum I c ((T.C.reorder T.e).parameter x)) ∂Measure.addHaar := by
  let f (y t : V) (x : T.C.Centre) := conj (c y) * (c t * (T.K x *
    (conj (heightShiftCharacter y (T.C.parameter x)) *
      heightShiftCharacter t ((T.C.reorder T.e).parameter x))))
  have hf (y t : V) : Integrable (f y t) Measure.addHaar :=
    ((T.entry_integrable y t).const_mul (c t)).const_mul _
  calc
    _ = ∑ y ∈ I, ∑ t ∈ I, ∫ x, f y t x ∂Measure.addHaar := by
      simp only [entry, f, integral_const_mul]
    _ = ∫ x, ∑ y ∈ I, ∑ t ∈ I, f y t x ∂Measure.addHaar := by
      rw [integral_finsetSum I (fun y _ => integrable_finsetSum I fun t _ => hf y t)]
      exact Finset.sum_congr rfl fun y _ => (integral_finsetSum I fun t _ => hf y t).symm
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [heightTranslateSum, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro y _
      unfold f
      ring

private theorem weight_integral (g : T.C.Centre → ℝ) :
    ∫ x, g x ∂T.weight = ∫ x, ‖T.K x‖ * g x ∂Measure.addHaar := by
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul₀ T.hK.norm.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]

private theorem weighted_square_integrable (C : HeightIntervalChart r) (I : Finset V)
    (c : V → ℂ) {k : C.Centre → ℂ} (hk : Integrable k Measure.addHaar) :
    Integrable (fun x => ‖k x‖ * ‖heightTranslateSum I c (C.parameter x)‖ ^ 2) Measure.addHaar := by
  obtain ⟨B,hB⟩ := C.translateSum_bound I c
  apply hk.norm.mul_bdd (c := B ^ 2)
  · exact (((continuous_heightTranslateSum I c).comp C.continuous_parameter).norm.pow 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2

theorem sum_entry_bound (I : Finset V) (c : V → ℂ) :
    ‖∑ y ∈ I, ∑ t ∈ I, conj (c y) * (c t * T.entry y t)‖ ≤
      (∫ x, ‖heightTranslateSum I c (T.C.parameter x)‖ ^ 2 ∂T.weight) +
      ∫ x, ‖heightTranslateSum I c ((T.C.reorder T.e).parameter x)‖ ^ 2 ∂T.weight := by
  rw [T.sum_entry, T.weight_integral, T.weight_integral,
    ← integral_add (weighted_square_integrable T.C I c T.hK)
      (weighted_square_integrable (T.C.reorder T.e) I c T.hK)]
  apply norm_integral_le_of_norm_le ((weighted_square_integrable T.C I c T.hK).add
    (weighted_square_integrable (T.C.reorder T.e) I c T.hK))
  refine Filter.Eventually.of_forall fun x => ?_
  change _ ≤ ‖T.K x‖ * ‖heightTranslateSum I c (T.C.parameter x)‖ ^ 2 +
    ‖T.K x‖ * ‖heightTranslateSum I c ((T.C.reorder T.e).parameter x)‖ ^ 2
  rw [norm_mul, norm_mul, RCLike.norm_conj, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (show ∀ a b : ℝ, a * b ≤ a ^ 2 + b ^ 2 from fun a b => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]) _ _

end IntervalGramTerm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every pair of translates has the same finite expansion in integrable interval
kernels, with the indicated restriction on single intervals. -/
def HasIntervalGramExpansion (v : V → E) (A : Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → IntervalGramTerm r),
    (∀ i, (T i).C.k = 1 → A) ∧ ∀ y t, ⟪v y, v t⟫_ℂ = ∑ i, (T i).entry y t

theorem HasIntervalGramExpansion.bound {v : (Fin r → ℝ) → E} {A : Prop}
    (h : HasIntervalGramExpansion v A) : HasIntervalHeightBound v A := by
  obtain ⟨ι, _, T, ha, he⟩ := h
  let C : ι ⊕ ι → HeightIntervalChart r :=
    Sum.elim (fun i => (T i).C) (fun i => (T i).C.reorder (T i).e)
  let ν : ∀ i, Measure (C i).Centre
    | .inl i => (T i).weight
    | .inr i => (T i).weight
  refine ⟨ι ⊕ ι, inferInstance, C, ν, ?_, ?_, ?_, ?_⟩
  · rintro (i|i) <;> exact (T i).weight_finite
  · rintro (i|i) <;> exact (T i).weight_ac
  · rintro (i|i) <;> exact ha i
  intro I c
  let w := ∑ y ∈ I, c y • v y
  have hw : ⟪w, w⟫_ℂ = ∑ i, ∑ y ∈ I, ∑ t ∈ I, conj (c y) * (c t * (T i).entry y t) := by
    unfold w
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, he, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hw' : ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [hw', hw]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (T i).sum_entry_bound I c)

end Langlands.Global.GeneralLinearResidual
