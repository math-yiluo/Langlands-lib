import Langlands.Global.GeneralLinearResidualDatumGramDecay

/-! # Decay along height rays in the initial Weyl integrals -/
noncomputable section
open NumberField MeasureTheory Langlands.Analysis
open scoped InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual
variable {a b : ℕ} {d : Fin b → ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- The real support functional evaluated on a height vector. -/
def heightRaySlope (u y : Y) : ℝ := ∑ j, u j * y j

theorem norm_weylHeightTest_ray (τ : Equiv.Perm (Fin b)) (y : Y) (t r : ℝ)
    (u x : DatumCentreSpace d) :
    ‖weylHeightTest τ (t • y) (r • y) (datumCentrePoint d u x)‖ =
      Real.exp (-(t * heightRaySlope u.val y)) * Real.exp (r * heightRaySlope (u.val ∘ τ) y) := by
  simp only [weylHeightTest, norm_mul, heightShiftCharacter, Complex.norm_exp, Complex.neg_re,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, datumCentrePoint,
    Complex.add_re, Complex.I_re, Complex.I_im, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
    Function.comp_apply, heightRaySlope, Finset.mul_sum, mul_zero, zero_mul, sub_zero, add_zero]
  congr 2
  · congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem heightShiftCharacter_ray (s : Z) (y : Y) (t : ℝ) :
    heightShiftCharacter (t • y) s = Complex.exp (-((∑ j, s j * y j) * (t : ℂ))) := by
  simp only [heightShiftCharacter, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {hd : ∑ i, (d i + 1) = a + 1}
    {C : DatumGramContour F a d hd} {hc : C.HasCorootChart} {u : DatumCentreSpace d}
    {φ : AdelicGL F (a + 1) → ℂ} {f : (Fin b → ℝ) → ℂ} {y : Fin b → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : (Fin b → ℝ) → E} {c : ℂ}

/-- A positive slope which dominates all the target slopes. -/
def IsDecayDirection (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (u : DatumCentreSpace d) (y : Y) : Prop :=
  0 < heightRaySlope u.val y ∧ ∀ i, heightRaySlope (u.val ∘ C.weylOrder hc i) y ≤ heightRaySlope u.val y

private theorem averagedPairing_ray_le (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (φ : AdelicGL F (a + 1) → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d) (y : Y) (t r : ℝ) :
    ‖C.averagedPairing hc φ f u (t • y) (r • y)‖ ≤
      ∑ i, (∫ x, ‖C.averagedKernel φ f u i x‖ ∂Measure.addHaar) *
        (Real.exp (-(t * heightRaySlope u.val y)) *
          Real.exp (r * heightRaySlope (u.val ∘ C.weylOrder hc i) y)) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Complex.norm_conj]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, norm_weylHeightTest_ray, integral_mul_const]

theorem IsDecayDirection.decay (H : C.IsDecayDirection hc u y)
    (he : ∀ y z, ⟪v y, v z⟫_ℂ = c * C.averagedPairing hc φ f u y z) :
    HasDecayingGramRay (fun t : ℝ => v (t • y)) := by
  let B (i : Fin C.l) := ∫ x, ‖C.averagedKernel φ f u i x‖ ∂Measure.addHaar
  let A := heightRaySlope u.val y
  let T (i : Fin C.l) := heightRaySlope (u.val ∘ C.weylOrder hc i) y
  refine HasDecayingGramRay.of_bound (B := ‖c‖ * ∑ i, B i) H.1 ?_ ?_
  · intro t ht
    rw [he, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (C.averagedPairing_ray_le hc φ f u y t t).trans (Finset.sum_le_sum fun i _ => ?_)
    change B i * (Real.exp (-(t * A)) * Real.exp (t * T i)) ≤ B i
    apply mul_le_of_le_one_right (show 0 ≤ B i by unfold B; positivity)
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have hi : t * T i ≤ t * A := mul_le_mul_of_nonneg_left (H.2 i) ht
    linarith
  · intro r
    refine ⟨‖c‖ * ∑ i, B i * Real.exp (r * T i), fun t => ?_⟩
    rw [he, norm_mul, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (C.averagedPairing_ray_le hc φ f u y t r).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    change B i * (Real.exp (-(t * A)) * Real.exp (r * T i)) = _
    rw [mul_comm (Real.exp (-(t * A))), ← mul_assoc]

theorem IsDecayDirection.positive [CompleteSpace E] (H : C.IsDecayDirection hc u y)
    (he : ∀ y z, ⟪v y, v z⟫_ℂ = c * C.averagedPairing hc φ f u y z)
    (w : E) {s : Z} (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s) :
    0 < heightRaySlope (fun j => (s j).re) y := by
  have h := (H.decay he).positive w (a := ∑ j, s j * y j) (fun t => (hp _).trans
    (heightShiftCharacter_ray s y t))
  simpa only [heightRaySlope, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using h

theorem averagedPairing_reverse_of_invariant (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (φ : AdelicGL F (a + 1) → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d)
    (hy : ∀ i j, y (C.weylOrder hc i j) = y j) (r t : ℝ) :
    C.averagedPairing hc φ f u ((-r) • y) ((-t) • y) =
      C.averagedPairing hc φ f u (t • y) (r • y) := by
  have he (i) (s : Z) (a : ℝ) :
      heightShiftCharacter (a • y) (s ∘ C.weylOrder hc i) = heightShiftCharacter (a • y) s := by
    rw [heightShiftCharacter_ray, heightShiftCharacter_ray]
    have h := Equiv.sum_comp (C.weylOrder hc i) (fun j => s j * y j)
    simp only [hy] at h
    rw [show (∑ j, (s ∘ C.weylOrder hc i) j * (y j : ℂ)) = _ from h]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [weylHeightTest, ← neg_smul, neg_neg, he]
  rw [mul_comm (heightShiftCharacter ((-r) • y) _)]

/-- A Weyl-invariant direction of positive slope precludes a pure exponential
evaluation of the translated family. -/
theorem IsDecayDirection.not_invariant [CompleteSpace E] (H : C.IsDecayDirection hc u y)
    (he : ∀ y z, ⟪v y, v z⟫_ℂ = c * C.averagedPairing hc φ f u y z)
    (w : E) {s : Z} (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s)
    (hy : ∀ i j, y (C.weylOrder hc i j) = y j) : False := by
  apply (H.decay he).not_exponential _ w (∑ j, s j * y j)
  · exact fun t => (hp _).trans (heightShiftCharacter_ray s y t)
  · intro r t
    rw [he, he, C.averagedPairing_reverse_of_invariant hc φ f u hy]

theorem sum_eq_zero_of_exponential [CompleteSpace E]
    (he : ∀ y z, ⟪v y, v z⟫_ℂ = c * C.averagedPairing hc φ f u y z)
    (w : E) {s : Z} (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s) :
    ∑ j, u.val j = 0 := by
  by_contra hn
  let y : Y := fun _ => ∑ j, u.val j
  have h : C.IsDecayDirection hc u y := by
    constructor
    · simpa only [heightRaySlope, y, ← Finset.sum_mul, sq] using sq_pos_of_ne_zero hn
    · intro i
      simp only [heightRaySlope, y, ← Finset.sum_mul, Function.comp_apply, Equiv.sum_comp, le_refl]
  exact h.not_invariant he w hp (fun _ _ => rfl)

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
