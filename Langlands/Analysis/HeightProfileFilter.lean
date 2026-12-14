import Langlands.Analysis.CompactHeightLaplace

/-! # Filtering compact height profiles by reflected multipliers -/

noncomputable section

set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate

namespace Langlands.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 1)

/-- Smooth compactly supported profiles in one height coordinate. -/
def smoothHeightProfiles : Submodule ℂ (V → ℂ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c _ hf => ⟨contDiff_const.smul hf.1,
    HasCompactSupport.smul_left (f := fun _ : V => c) hf.2⟩

local notation "P" => smoothHeightProfiles

private def phase (z : ℂ) (x : V) := Complex.exp (-(z * (x 0 : ℂ)))

private theorem phase_integrable (z : ℂ) (f : P) : Integrable fun x => phase z x * f.val x := by
  have hp : Continuous (phase z) := by unfold phase; fun_prop
  exact (hp.mul f.property.1.continuous).integrable_of_hasCompactSupport f.property.2.mul_left

/-- Evaluation of the Laplace transform as a linear functional. -/
def heightProfileEval (z : ℂ) : P →ₗ[ℂ] ℂ where
  toFun f := ∫ x, phase z x * f.val x
  map_add' f g := by
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (phase_integrable z f) (phase_integrable z g)
  map_smul' c f := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_left_comm _ _ _)

theorem heightProfileEval_eq (z : ℂ) (f : P) :
    heightProfileEval z f = compactHeightLaplace f.val (fun _ => z) := by
  change (∫ x, phase z x * f.val x) = ∫ x : V, Complex.exp (-∑ j, z * (x j : ℂ)) * f.val x
  simp [phase]

/-- Reflection with complex conjugation. -/
def heightProfileReflect (f : P) : P := by
  refine ⟨fun x => conj (f.val (-x)), Complex.conjCLE.contDiff.comp
    (f.property.1.comp contDiff_id.neg), ?_⟩
  exact (f.property.2.comp_homeomorph (Homeomorph.neg V)).comp_left (map_zero (conj : ℂ →+* ℂ))

theorem heightProfileEval_reflect (z : ℂ) (f : P) :
    heightProfileEval z (heightProfileReflect f) = conj (heightProfileEval (-conj z) f) := by
  change (∫ x, phase z x * conj (f.val (-x))) = conj (∫ x, phase (-conj z) x * f.val x)
  rw [← integral_conj, ← integral_neg_eq_self (fun x => conj (phase (-conj z) x * f.val x)) volume]
  simp [phase, ← Complex.exp_conj]

variable {ι : Type*} [Fintype ι] (D : ι → P → P) (δ : ℝ) (H : ι → ℂ → ℂ)

/-- Each correction belongs to the range of a difference operator. -/
def heightProfileFilter (f : P) : P :=
  f - (δ : ℂ) • ∑ i, D i (heightProfileReflect (D i (heightProfileReflect f)))

/-- The multiplier of the filter on the whole complex line. -/
def heightFilterSymbol (z : ℂ) : ℂ :=
  1 - (δ : ℂ) * ∑ i, H i z * conj (H i (-conj z))

theorem heightProfileEval_filter (h : ∀ i f z, heightProfileEval z (D i f) =
    H i z * heightProfileEval z f) (f : P) (z : ℂ) :
    heightProfileEval z (heightProfileFilter D δ f) = heightFilterSymbol δ H z * heightProfileEval z f := by
  simp only [heightProfileFilter, map_sub, map_smul, map_sum, h, heightProfileEval_reflect,
    map_mul, map_neg, Complex.conj_conj, neg_neg, smul_eq_mul, heightFilterSymbol,
    sub_mul, one_mul, mul_assoc, Finset.sum_mul]

theorem heightProfileEval_iterate_filter (h : ∀ i f z, heightProfileEval z (D i f) =
    H i z * heightProfileEval z f) (f : P) (z : ℂ) (n : ℕ) :
    heightProfileEval z ((heightProfileFilter D δ)^[n] f) =
      heightFilterSymbol δ H z ^ n * heightProfileEval z f := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', heightProfileEval_filter D δ H h,
      ih, pow_succ', mul_assoc]

theorem apply_iterate_heightProfileFilter (L : P →ₗ[ℂ] ℂ) (h : ∀ i f, L (D i f) = 0)
    (f : P) (n : ℕ) : L ((heightProfileFilter D δ)^[n] f) = L f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', heightProfileFilter, h, ih]

theorem heightFilterSymbol_imaginary (y : ℝ) :
    heightFilterSymbol δ H (y * Complex.I) =
      ((1 - δ * ∑ i, ‖H i (y * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  simp [heightFilterSymbol, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A single scaling gives a contraction everywhere on the axis and a
strict contraction off the common zero set. -/
theorem exists_heightFilterSymbol_contraction {M : ℝ}
    (hM : ∀ y : ℝ, ∑ i, ‖H i (y * Complex.I)‖ ^ 2 ≤ M) :
    ∃ t : ℝ, ∀ y : ℝ, ‖heightFilterSymbol t H (y * Complex.I)‖ ≤ 1 ∧
      ((∃ i, H i (y * Complex.I) ≠ 0) → ‖heightFilterSymbol t H (y * Complex.I)‖ < 1) := by
  have hm : 0 ≤ M := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hM 0)
  let t := 1 / (M + 1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, fun y => ?_⟩
  have hu : t * ∑ i, ‖H i (y * Complex.I)‖ ^ 2 < 1 := by
    refine (mul_le_mul_of_nonneg_left (hM y) ht.le).trans_lt ?_
    unfold t
    field_simp
    linarith
  rw [heightFilterSymbol_imaginary, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hu)]
  refine ⟨sub_le_self _ (mul_nonneg ht.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)), ?_⟩
  rintro ⟨i, hi⟩
  exact sub_lt_self _ (mul_pos ht (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) _⟩))

end Langlands.Analysis
