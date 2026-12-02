import Langlands.Shimura.Unitary.HarrisArchimedeanPair
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Tangent curves of the Harris similitude group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open NormedSpace
open scoped Matrix Matrix.Norms.Operator

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

private def harrisMatrixExpUnit (X : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := exp X
  inv := exp (-X)
  val_inv := by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel,
    exp_zero]
  inv_val := by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel,
    exp_zero]

private theorem signatureAdjoint_exp (r : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    signatureAdjoint n r (exp X) = exp (signatureAdjoint n r X) := by
  change (signatureUnit n r : Matrix (Fin n) (Fin n) ℂ) * star (exp X) *
      (↑(signatureUnit n r)⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
    exp ((signatureUnit n r : Matrix (Fin n) (Fin n) ℂ) * star X *
      (↑(signatureUnit n r)⁻¹ : Matrix (Fin n) (Fin n) ℂ))
  rw [star_exp, Matrix.exp_units_conj]

/-- The exponential curve of a real-form tangent of the Harris similitude group. -/
def harrisExpCurve (x : HarrisLieAlgebra n I) (hx : x ∈ harrisRealForm n I d) (t : ℝ) :
    HarrisRealGroup n I d := by
  let ms := MulEquiv.piUnits.symm fun j : I => harrisMatrixExpUnit (t • x.matrices j)
  let mult := Units.mk0 (Real.exp (t * x.factor.re)) (Real.exp_ne_zero _)
  refine ⟨(ms, mult), (harrisArchimedeanInvolution n I d).mem_similitudes_iff _ |>.mpr ?_⟩
  funext j
  let r := if j = d then n - 1 else n
  let X := x.matrices j
  let adj := signatureAdjoint n r
  let c := x.factor.re
  have hX : X + adj X = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c := congrFun hx.2 j
  have hsum : t • X + adj (t • X) = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (t * c) := by
    rw [map_smul, ← smul_add, hX, Algebra.smul_def, map_mul]
  have hcomm : Commute (t • X) (adj (t • X)) := by
    rw [show adj (t • X) = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (t * c) - t • X from
      eq_sub_of_add_eq' hsum]
    have hc : Commute (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (t * c)) (t • X) :=
      Algebra.commutes _ _
    exact hc.symm.sub_right (Commute.refl _)
  change exp (t • X) * adj (exp (t • X)) =
    algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (Real.exp (t * c))
  rw [signatureAdjoint_exp, ← Matrix.exp_add_of_commute _ _ hcomm, hsum,
    Real.exp_eq_exp_ℝ]
  exact (NormedSpace.map_exp (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ))
    (continuous_algebraMap _ _) (t * c)).symm

@[simp] theorem harrisExpCurve_multiplier (x : HarrisLieAlgebra n I) (hx : x ∈ harrisRealForm n I d)
    (t : ℝ) :
    (((harrisArchimedeanInvolution n I d).multiplier (harrisExpCurve x hx t) : ℝˣ) : ℝ) =
      Real.exp (t * x.factor.re) := rfl

@[simp] theorem harrisExpCurve_matrices (x : HarrisLieAlgebra n I) (hx : x ∈ harrisRealForm n I d)
    (t : ℝ) (j : I) :
    ((harrisExpCurve x hx t).val.1 : I → Matrix (Fin n) (Fin n) ℂ) j =
      exp (t • x.matrices j) := rfl

@[simp] theorem harrisExpCurve_zero (x : HarrisLieAlgebra n I) (hx : x ∈ harrisRealForm n I d) :
    harrisExpCurve x hx 0 = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    funext j
    change exp ((0 : ℝ) • x.matrices j) = 1
    simp
  · apply Units.ext
    change Real.exp (0 * x.factor.re) = 1
    simp

/-- Every element of the Harris real form is the tangent of an entrywise differentiable
curve at the identity. -/
theorem isHarrisTangent_harrisExpCurve (x : HarrisLieAlgebra n I) (hx : x ∈ harrisRealForm n I d) :
    IsHarrisTangent n I d (harrisExpCurve x hx) x := by
  refine ⟨harrisExpCurve_zero x hx, ?_, ?_⟩
  · simp only [harrisExpCurve_multiplier]
    have he := (((hasDerivAt_id (0 : ℝ)).mul_const x.factor.re).exp).ofReal_comp
    have hc : ((x.factor.re : ℝ) : ℂ) = x.factor := by
      apply Complex.ext <;> simp [hx.1]
    simpa [hc] using he
  · intro j a b
    simp only [harrisExpCurve_matrices]
    have he := hasDerivAt_exp_smul_const (𝕂 := ℝ) (x.matrices j) (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at he
    let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)
    exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he

private theorem harrisInvolution_smul (c : ℂ) (X : I → Matrix (Fin n) (Fin n) ℂ) :
    harrisArchimedeanInvolution n I d (c • X) =
      star c • harrisArchimedeanInvolution n I d X := by
  funext j
  let J := signatureMatrix n (if j = d then n - 1 else n)
  change J * star (c • X j) * J = star c • (J * star (X j) * J)
  rw [star_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Complex conjugation of the Harris Lie algebra with respect to the real matrix form. -/
def harrisLieConjugation (n : ℕ) (I : Type*) [DecidableEq I] (d : I) :
    HarrisLieAlgebra n I →ₛₗ[starRingEnd ℂ] HarrisLieAlgebra n I where
  toFun x := HarrisLieAlgebra.mk (star x.factor)
    (star x.factor • 1 - harrisArchimedeanInvolution n I d x.matrices)
  map_add' x y := by
    apply HarrisLieAlgebra.ext
    · change star (x.factor + y.factor) = star x.factor + star y.factor
      rw [star_add]
    · let adj := harrisArchimedeanInvolution n I d
      change star (x.factor + y.factor) • (1 : I → Matrix (Fin n) (Fin n) ℂ) -
        adj (x.matrices + y.matrices) =
        (star x.factor • 1 - adj x.matrices) + (star y.factor • 1 - adj y.matrices)
      rw [star_add, add_smul, adj.apply_add]
      abel
  map_smul' c x := by
    apply HarrisLieAlgebra.ext
    · change star (c * x.factor) = star c * star x.factor
      exact map_mul (starRingEnd ℂ) _ _
    · let adj := harrisArchimedeanInvolution n I d
      change star (c * x.factor) • (1 : I → Matrix (Fin n) (Fin n) ℂ) - adj (c • x.matrices) =
        star c • (star x.factor • 1 - adj x.matrices)
      have h : star (c * x.factor) = star c * star x.factor := map_mul (starRingEnd ℂ) _ _
      have hAdj : adj (c • x.matrices) = star c • adj x.matrices :=
        harrisInvolution_smul (d := d) _ _
      rw [h, mul_smul, smul_sub, hAdj]

@[simp] theorem harrisLieConjugation_factor (x : HarrisLieAlgebra n I) :
    (harrisLieConjugation n I d x).factor = star x.factor := rfl

@[simp] theorem harrisLieConjugation_matrices (x : HarrisLieAlgebra n I) :
    (harrisLieConjugation n I d x).matrices =
      star x.factor • 1 - harrisArchimedeanInvolution n I d x.matrices := rfl

theorem harrisLieConjugation_involutive : Function.Involutive (harrisLieConjugation n I d) := by
  intro x
  apply HarrisLieAlgebra.ext
  · simp
  · let adj := harrisArchimedeanInvolution n I d
    simp only [harrisLieConjugation_matrices, harrisLieConjugation_factor, star_star]
    change x.factor • (1 : I → Matrix (Fin n) (Fin n) ℂ) -
      adj (star x.factor • 1 - adj x.matrices) = x.matrices
    rw [map_sub adj.linear, harrisInvolution_smul, star_star, adj.apply_one, adj.apply_apply,
      sub_sub_cancel]

/-- The real-form condition is the fixed-space condition for Harris Lie conjugation. -/
theorem harrisRealForm_iff_conjugation_eq (x : HarrisLieAlgebra n I) :
    x ∈ harrisRealForm n I d ↔ harrisLieConjugation n I d x = x := by
  have hscalar : algebraMap ℝ (I → Matrix (Fin n) (Fin n) ℂ) x.factor.re =
      (x.factor.re : ℂ) • (1 : I → Matrix (Fin n) (Fin n) ℂ) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ, Algebra.algebraMap_eq_smul_one]
    rfl
  constructor
  · intro hx
    have hc : star x.factor = x.factor := by
      apply Complex.ext <;> simp [hx.1]
    have hr : (x.factor.re : ℂ) = x.factor := by
      apply Complex.ext <;> simp [hx.1]
    apply HarrisLieAlgebra.ext
    · exact hc
    · simp only [harrisLieConjugation_matrices, hc]
      rw [← hr, ← hscalar, ← hx.2, add_sub_cancel_right]
  · intro hx
    have hc := congrArg HarrisLieAlgebra.factor hx
    simp only [harrisLieConjugation_factor] at hc
    have him : x.factor.im = 0 := by
      have H := congrArg Complex.im hc
      simp at H
      linarith
    have hr : (x.factor.re : ℂ) = x.factor := by
      apply Complex.ext <;> simp [him]
    have hX := congrArg HarrisLieAlgebra.matrices hx
    simp only [harrisLieConjugation_matrices, hc] at hX
    refine ⟨him, ?_⟩
    rw [hscalar, hr]
    exact (sub_eq_iff_eq_add.mp hX).symm

/-- The real form spans the full complex Harris Lie algebra over `ℂ`. -/
theorem harrisRealForm_span : Submodule.span ℂ (harrisRealForm n I d) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  let s := harrisLieConjugation n I d
  have hinv := harrisLieConjugation_involutive (n := n) (I := I) (d := d) x
  change s (s x) = x at hinv
  have h₁ : x + s x ∈ harrisRealForm n I d := by
    rw [harrisRealForm_iff_conjugation_eq]
    change s (x + s x) = _
    rw [map_add, hinv, add_comm]
  have h₂ : Complex.I • (x - s x) ∈ harrisRealForm n I d := by
    rw [harrisRealForm_iff_conjugation_eq]
    change s (Complex.I • (x - s x)) = _
    rw [map_smulₛₗ, map_sub, hinv]
    rw [show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]
  have he : x = (1 / 2 : ℂ) • (x + s x) +
      (-Complex.I / 2) • (Complex.I • (x - s x)) := by
    rw [smul_smul, div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg, smul_add, smul_sub]
    module
  rw [he]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h₁))
    (Submodule.smul_mem _ _ (Submodule.subset_span h₂))

end Langlands.Shimura
