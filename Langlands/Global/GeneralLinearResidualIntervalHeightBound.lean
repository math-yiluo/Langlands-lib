import Langlands.Global.GeneralLinearResidualDatumGramMajorant
import Langlands.Global.GeneralLinearResidualIntervalHeightChart

/-! # Gram bounds from measures on interval centres -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis
namespace Langlands.Global.GeneralLinearResidual

variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
local notation "Z" => (Fin r → ℂ)

/-- The multiplier for a finite linear combination of height translates. -/
def heightTranslateSum (I : Finset V) (c : V → ℂ) (z : Z) : ℂ :=
  ∑ y ∈ I, c y * heightShiftCharacter y z

theorem continuous_heightTranslateSum (I : Finset V) (c : V → ℂ) :
    Continuous (heightTranslateSum I c) := by
  unfold heightTranslateSum heightShiftCharacter
  fun_prop

namespace HeightIntervalChart

variable (C : HeightIntervalChart r)

theorem parameter_embedding : MeasurableEmbedding C.parameter :=
  C.continuous_parameter.measurableEmbedding C.parameter_injective

theorem translateSum_bound (I : Finset V) (c : V → ℂ) :
    ∃ B : ℝ, ∀ x : C.Centre, ‖heightTranslateSum I c (C.parameter x)‖ ≤ B := by
  refine ⟨∑ y ∈ I, ‖c y * heightShiftCharacter y (C.parameter 0)‖, fun x => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => le_of_eq ?_)
  simp only [norm_mul, heightShiftCharacter, Complex.norm_exp, Complex.neg_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, parameter]

theorem integrable_translateSum_sq (ν : Measure C.Centre) [IsFiniteMeasure ν]
    (I : Finset V) (c : V → ℂ) :
    Integrable (fun z => ‖heightTranslateSum I c z‖ ^ 2) (ν.map C.parameter) := by
  apply C.parameter_embedding.integrable_map_iff.mpr
  obtain ⟨B, hB⟩ := C.translateSum_bound I c
  apply (integrable_const (μ := ν) (B ^ 2)).mono'
  · exact (((continuous_heightTranslateSum I c).norm.pow 2).comp
      C.continuous_parameter).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2

end HeightIntervalChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A finite family of absolutely continuous centre distributions controls the Gram
forms of translates. `A` is required whenever a single interval occurs. -/
def HasIntervalHeightBound (v : V → E) (A : Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (C : ι → HeightIntervalChart r)
      (ν : ∀ i, Measure (C i).Centre),
    (∀ i, IsFiniteMeasure (ν i)) ∧ (∀ i, ν i ≪ Measure.addHaar) ∧
    (∀ i, (C i).k = 1 → A) ∧
    ∀ (I : Finset V) (c : V → ℂ),
      ‖∑ y ∈ I, c y • v y‖ ^ 2 ≤ ∑ i, ∫ x, ‖heightTranslateSum I c ((C i).parameter x)‖ ^ 2 ∂ν i

theorem HasIntervalHeightBound.majorant {v : (Fin r → ℝ) → E} {A : Prop}
    {P : (Fin r → ℂ) → Prop} (h : HasIntervalHeightBound v A)
    (hp : A → ∀ e : Equiv.Perm (Fin r), P (fun i => (intervalExponent r (e i) : ℂ))) :
    HasHeightShiftMajorant v P := by
  obtain ⟨ι, _, C, ν, hfin, hac, ha, hb⟩ := h
  let μ : ι → Measure Z := fun i => (ν i).map (C i).parameter
  have hμ : ∀ i, IsFiniteMeasure (μ i) := fun i => by unfold μ; infer_instance
  have hae (p : Z → Prop) (h : ∀ i x, p ((C i).parameter x)) : ∀ᵐ z ∂(∑ i, μ i), p z := by
    rw [ae_iff, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    change (ν i).map (C i).parameter {z | ¬ p z} = 0
    rw [(C i).parameter_embedding.map_apply]
    convert measure_empty (μ := ν i) using 2
    exact Set.eq_empty_of_forall_notMem fun x hx => hx (h i x)
  refine ⟨∑ i, μ i, r, inferInstance, hae _ (fun i => (C i).parameter_reflection),
    hae _ (fun i => (C i).parameter_re_bound), ?_, ?_⟩
  · intro z hz e
    rw [Measure.finsetSum_apply] at hz
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hone : (C i).k = 1 := by
      have := (C i).hk
      by_contra hn
      exact hi ((C i).map_singleton_eq_zero (by omega) (hac i) z)
    change (ν i).map (C i).parameter {z} ≠ 0 at hi
    rw [(C i).parameter_embedding.map_apply] at hi
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hi
    change (C i).parameter x = z at hx
    obtain ⟨f, hf⟩ := (C i).parameter_one hone x
    rw [← hx, show (C i).parameter x ∘ e = (fun j => (intervalExponent r ((e.trans f) j) : ℂ))
      from funext fun j => hf (e j)]
    exact hp (ha i hone) _
  · intro I c
    change _ ≤ ∫ z, ‖heightTranslateSum I c z‖ ^ 2 ∂(∑ i, μ i)
    rw [integral_finsetSum_measure (fun i _ => (C i).integrable_translateSum_sq (ν i) I c)]
    refine (hb I c).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    exact ((C i).parameter_embedding.integral_map (μ := ν i) (fun z => ‖heightTranslateSum I c z‖ ^ 2)).symm

end Langlands.Global.GeneralLinearResidual
