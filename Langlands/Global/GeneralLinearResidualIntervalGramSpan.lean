import Langlands.Global.GeneralLinearResidualIntervalGramTerm

/-! # Weyl translation factors and finite sums of interval integrals -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis
open scoped ComplexConjugate InnerProductSpace
namespace Langlands.Global.GeneralLinearResidual

variable {r : ℕ}
local notation "Y" => (Fin r → ℝ)
local notation "Z" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)

/-- Holomorphic translation factor of the conjugated Gram pairing. -/
def weylHeightTest (τ : W) (y z : Y) (s : Z) : ℂ :=
  heightShiftCharacter y s * heightShiftCharacter (-z) (s ∘ τ)

theorem weylHeightTest_differentiable (τ : W) (y z : Y) :
    Differentiable ℂ (weylHeightTest τ y z) := by
  unfold weylHeightTest heightShiftCharacter
  simp only [Function.comp_apply]
  fun_prop

theorem weylHeightTest_conj (τ : W) (y z : Y) (s : Z) :
    conj (weylHeightTest τ y z s) = conj (heightShiftCharacter y s) *
      heightShiftCharacter z (fun i => -conj (s (τ i))) := by
  rw [weylHeightTest, map_mul]
  congr 1
  simp only [heightShiftCharacter, ← Complex.exp_conj, map_neg, map_sum, map_mul,
    Complex.conj_ofReal, Function.comp_apply, Pi.neg_apply, Complex.ofReal_neg, mul_neg, neg_mul]

theorem norm_weylHeightTest_eq (τ : W) (y z : Y) {s t : Z} (h : ∀ i, (s i).re = (t i).re) :
    ‖weylHeightTest τ y z s‖ = ‖weylHeightTest τ y z t‖ := by
  simp only [weylHeightTest, norm_mul, heightShiftCharacter, Complex.norm_exp, Complex.neg_re,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Function.comp_apply, h]

/-- Finite sums of interval Gram entries, with condition `A` required for
any term supported on a single interval. -/
def intervalGramSpan (r : ℕ) (A : Prop) : Submodule ℂ ((Fin r → ℝ) → (Fin r → ℝ) → ℂ) where
  carrier := {f | ∃ (ι : Type) (_ : Fintype ι) (T : ι → IntervalGramTerm r),
    (∀ i, (T i).C.k = 1 → A) ∧ ∀ y z, f y z = ∑ i, (T i).entry y z}
  zero_mem' := by
    refine ⟨Empty, inferInstance, Empty.elim, fun i => Empty.elim i, fun y z => ?_⟩
    simp
  add_mem' := by
    rintro f g ⟨ι, _, T, hT, hf⟩ ⟨κ, _, U, hU, hg⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim T U, ?_, fun y z => ?_⟩
    · rintro (i|i) <;> [exact hT i; exact hU i]
    · simp only [Pi.add_apply, hf, hg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  smul_mem' := by
    rintro c f ⟨ι, _, T, hT, hf⟩
    let U (i : ι) : IntervalGramTerm r :=
      ⟨(T i).C, (T i).e, fun x => c * (T i).K x, (T i).hK.const_mul c⟩
    refine ⟨ι, inferInstance, U, hT, fun y z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [U, IntervalGramTerm.entry, mul_assoc, integral_const_mul]

theorem intervalGramSpan_of_weylIntegral {A : Prop} (C : HeightIntervalChart r)
    (hA : C.k = 1 → A) (τ : W) {K : C.Centre → ℂ} (hK : Integrable K Measure.addHaar) :
    (fun y z => conj (∫ x, K x * weylHeightTest τ y z (C.parameter x) ∂Measure.addHaar)) ∈
      intervalGramSpan r A := by
  obtain ⟨e, he⟩ := C.exists_parameter_reflection
  have hk : Integrable (fun x => conj (K x)) Measure.addHaar :=
    hK.mono (Complex.continuous_conj.comp_aestronglyMeasurable hK.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => le_of_eq (Complex.norm_conj _))
  let T : IntervalGramTerm r := ⟨C, τ.trans e, fun x => conj (K x), hk⟩
  refine ⟨Unit, inferInstance, fun _ => T, fun _ => hA, fun y z => ?_⟩
  dsimp only
  rw [Fintype.sum_unique, ← integral_conj]
  unfold IntervalGramTerm.entry
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [T]
  rw [map_mul, weylHeightTest_conj]
  have h : (C.reorder (τ.trans e)).parameter x = fun i => -conj (C.parameter x (τ i)) :=
    funext fun i => he x (τ i)
  change _ = conj (K x) * (conj (heightShiftCharacter y (C.parameter x)) *
    heightShiftCharacter z ((C.reorder (τ.trans e)).parameter x))
  rw [h]

theorem hasIntervalGramExpansion_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Y → E) (A : Prop) : HasIntervalGramExpansion v A ↔
      (fun y z => ⟪v y, v z⟫_ℂ) ∈ intervalGramSpan r A := Iff.rfl

end Langlands.Global.GeneralLinearResidual
