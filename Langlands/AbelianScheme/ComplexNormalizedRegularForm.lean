import Langlands.AbelianScheme.ComplexRegularModule
import Langlands.Shimura.PEL.RegularHodgeConjugate
import Mathlib.RingTheory.Flat.Basic

/-! # The normalized rational regular Riemann form -/

noncomputable section

open scoped TensorProduct

namespace Langlands.AbelianScheme.ComplexExponentialSystem

open Langlands.Shimura.RegularHodge

variable (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  {A : Type} [Ring A] [Algebra ℚ A]
  (i : A →ₐ[ℚ] End0 X)
  (f : u.RegularPeriodFrame i)
  (Ω : ComplexRiemannForm (u.obj X).periodLattice)

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "e" => u.realRegularPeriodEquiv i f
local notation "k" => u.realRegularPeriodHom i f

/-- The normalized rational form uses the negative of the actual period
form to accompany the conjugated complex structure. -/
def normalizedRegularForm : LinearMap.BilinForm ℚ A := by
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  exact -((u.obj X).rationalRiemannForm Ω).compl₁₂
    (f.restrictScalars ℚ).toLinearMap (f.restrictScalars ℚ).toLinearMap

/-- Under the actual Lie realization the scalar extension of the
normalized form is the negative of the real Riemann form. -/
theorem normalizedRegularForm_real (x y : B) :
    (u.normalizedRegularForm i f Ω).baseChange ℝ x y = -Ω.realForm (e x) (e y) := by
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  let g := LinearEquiv.baseChange ℚ ℝ A (ℚ ⊗[ℤ] (u.obj X).periodLattice) (f.restrictScalars ℚ)
  change (u.normalizedRegularForm i f Ω).baseChange ℝ x y =
    -Ω.realForm ((u.obj X).realPeriodEquiv (g x)) ((u.obj X).realPeriodEquiv (g y))
  rw [(u.obj X).realPeriodEquiv_rationalRiemannForm]
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, neg_add]
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz, neg_add]
    | tmul t b =>
      simp only [g, normalizedRegularForm, LinearMap.BilinForm.baseChange_tmul,
        LinearEquiv.baseChange_tmul, LinearMap.neg_apply, LinearMap.compl₁₂_apply,
        LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, neg_smul]

/-- The normalized form is alternating by injectivity of the real
coefficient map. -/
theorem normalizedRegularForm_isAlt : (u.normalizedRegularForm i f Ω).IsAlt := by
  intro a
  have h := u.normalizedRegularForm_real i f Ω ((1 : ℝ) ⊗ₜ[ℚ] a) ((1 : ℝ) ⊗ₜ[ℚ] a)
  rw [Ω.alternating.self_eq_zero, neg_zero, LinearMap.BilinForm.baseChange_tmul,
    mul_one, ← Algebra.algebraMap_eq_smul_one] at h
  exact (algebraMap ℚ ℝ).injective (h.trans (map_zero _).symm)

private theorem normalizedComplexStructure_apply (x : B) :
    e (x * conjugateHom k Complex.I) = -Complex.I • e x := by
  rw [conjugateHom_I, mul_neg, map_neg, realRegularPeriodHom_apply, neg_smul]

/-- Conjugating the complex structure preserves the form-invariance
identity because both arguments change sign. -/
theorem normalizedRegularForm_complex_invariant (x y : B) :
    (u.normalizedRegularForm i f Ω).baseChange ℝ
        (x * conjugateHom k Complex.I) (y * conjugateHom k Complex.I) =
      (u.normalizedRegularForm i f Ω).baseChange ℝ x y := by
  rw [u.normalizedRegularForm_real, u.normalizedRegularForm_real,
    u.normalizedComplexStructure_apply, u.normalizedComplexStructure_apply]
  simpa only [neg_smul, map_neg, LinearMap.neg_apply, neg_neg] using
    congrArg Neg.neg (Ω.complex_invariant (e x) (e y))

/-- The sign change of the form and that of the complex structure cancel
in the positivity inequality. -/
theorem normalizedRegularForm_positive (x : B) (hx : x ≠ 0) :
    0 < (u.normalizedRegularForm i f Ω).baseChange ℝ x (x * conjugateHom k Complex.I) := by
  rw [u.normalizedRegularForm_real, u.normalizedComplexStructure_apply, neg_smul, map_neg, neg_neg]
  exact Ω.positive (e x) (fun he => hx ((e).map_eq_zero_iff.mp he))

/-- The normalized rational form is nondegenerate. A vector in either
radical would give a real vector violating the positivity inequality. -/
theorem normalizedRegularForm_nondegenerate : (u.normalizedRegularForm i f Ω).Nondegenerate := by
  let ψ := u.normalizedRegularForm i f Ω
  have hal := u.normalizedRegularForm_isAlt i f Ω
  have hl (a : A) (ha : ∀ b : A, ψ a b = 0) : a = 0 := by
    let v : B := (1 : ℝ) ⊗ₜ[ℚ] a
    have hv (y : B) : ψ.baseChange ℝ v y = 0 := by
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => rw [map_add, hy, hz, add_zero]
      | tmul r b =>
        change ψ.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] a) (r ⊗ₜ[ℚ] b) = 0
        rw [LinearMap.BilinForm.baseChange_tmul, ha b, zero_smul]
    have he : v = 0 := by
      by_contra hne
      exact (u.normalizedRegularForm_positive i f Ω v hne).ne'
        (hv (v * conjugateHom k Complex.I))
    exact Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective
      (he.trans (map_zero (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] B)).symm)
  refine ⟨hl, fun a ha => hl a (fun b => ?_)⟩
  rw [← neg_neg (ψ a b), hal.neg_eq a b, ha b, neg_zero]

end Langlands.AbelianScheme.ComplexExponentialSystem
