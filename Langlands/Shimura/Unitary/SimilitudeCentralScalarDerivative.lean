import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction

/-! # The real scalar derivative of a Harris automorphic form -/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.KottwitzReal

/-- The real exponential as a curve of positive scalar units. -/
def positiveRealScalarExp (t : ℝ) : positiveRealScalars :=
  ⟨Units.mk0 (Real.exp t) (Real.exp_ne_zero t), Real.exp_pos t⟩

theorem positiveRealScalarExp_zero : positiveRealScalarExp 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact Real.exp_zero

end Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "R" => (ℝ ⊗[ℚ] A)
local notation "ν" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real

/-- The tangent of the positive diagonal scalar group in the real Lie algebra. -/
def positiveRealScalarLieGenerator : D.realLieAlgebra :=
  ⟨1, 2, by rw [AlgebraInvolution.apply_one, Algebra.algebraMap_eq_smul_one, two_smul]⟩

omit [IsScalarTower E F A] in
theorem lieMultiplier_positiveRealScalarLieGenerator :
    ν D.positiveRealScalarLieGenerator = 2 := by
  apply lieMultiplier_eq
  exact (show (1 : R) + ((σ).baseChange ℝ) 1 = algebraMap ℝ R 2 by
    rw [AlgebraInvolution.apply_one, Algebra.algebraMap_eq_smul_one, two_smul])

/-- Exponentiating the infinitesimal scalar gives the diagonal scalar exponential. -/
theorem pointsExp_positiveRealScalarLieGenerator (t : ℝ) :
    D.pointsExp C (t • D.positiveRealScalarLieGenerator) =
      scalarPoint σ (positiveRealScalarExp t).val := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change D.realExp C (t • (1 : R)) = algebraMap ℝ R (Real.exp t)
    rw [← Algebra.algebraMap_eq_smul_one, realExp_algebraMap]
  · apply Units.ext
    change Real.exp (ν (t • D.positiveRealScalarLieGenerator)) = Real.exp t ^ 2
    rw [map_smul, lieMultiplier_positiveRealScalarLieGenerator, smul_eq_mul, mul_two,
      Real.exp_add, pow_two]

/-- Evaluation of the real exponential curve differentiates to the actual right
Lie action on automorphic forms. -/
theorem hasDerivAt_automorphicPointsExp (f : D.automorphicForms C) (a : D.AdelicPoints)
    (X : D.realLieAlgebra) :
    HasDerivAt (fun t : ℝ => f.val (a.1 * D.pointsExp C (t • X), a.2))
      ((D.automorphicLie C ((1 : ℂ) ⊗ₜ[ℝ] X) f).val a) 0 := by
  let g := D.automorphicToSmooth C f
  obtain ⟨Ω, F₀, hΩ, ha, hF₀, hloc⟩ := smoothFunctions_isSmoothIn g a.2 a.1
  have hd := hasDerivAt_of_localModel (C := C) hΩ hF₀ hloc X ha
  change HasDerivAt (fun t : ℝ => g.val (a.1 * D.pointsExp C (t • X), a.2))
    ((D.automorphicToSmooth C (D.automorphicLie C ((1 : ℂ) ⊗ₜ[ℝ] X) f)).val a) 0
  rw [automorphicToSmooth_automorphicLie, smoothLie_tmul, one_smul,
    smoothDerivative_apply_coe, D.rightDerivative_eq_of_localModel hΩ hF₀ hloc X ha]
  exact hd

variable (χ : positiveRealScalars →* ℂˣ)

local notation "z" => D.positiveRealScalarStabilizer C
local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)

/-- A nonzero automorphic vector of character `χ` gives the derivative of `χ`
by evaluation at a point where the vector is nonzero. -/
theorem exists_hasDerivAt_automorphicCentralCharacter (f : Aχ) (hf : f ≠ 0) :
    ∃ c : ℂ, HasDerivAt (fun t => (χ (positiveRealScalarExp t) : ℂ)) c 0 := by
  have hpoint : ∃ a : D.AdelicPoints, f.val.val a ≠ 0 := by
    by_contra! h
    apply hf
    exact Subtype.ext (Subtype.ext (funext h))
  obtain ⟨a, ha⟩ := hpoint
  have hd := D.hasDerivAt_automorphicPointsExp C f.val a D.positiveRealScalarLieGenerator
  simp_rw [D.pointsExp_positiveRealScalarLieGenerator C, D.automorphicPositiveRealScalar_apply C χ f]
    at hd
  refine ⟨(D.automorphicLie C Z f.val).val a * (f.val.val a)⁻¹, ?_⟩
  simpa only [mul_assoc, mul_inv_cancel₀ ha, mul_one] using hd.mul_const (f.val.val a)⁻¹

/-- The derivative of the positive central character acts by the corresponding
scalar on every automorphic form of that character. -/
theorem automorphicLie_positiveRealScalar_eq_smul {c : ℂ}
    (hc : HasDerivAt (fun t => (χ (positiveRealScalarExp t) : ℂ)) c 0) (f : Aχ) :
    D.automorphicLie C Z f.val = c • f.val := by
  apply Subtype.ext
  funext a
  have hd := D.hasDerivAt_automorphicPointsExp C f.val a D.positiveRealScalarLieGenerator
  simp_rw [D.pointsExp_positiveRealScalarLieGenerator C, D.automorphicPositiveRealScalar_apply C χ f]
    at hd
  exact hd.unique (hc.mul_const (f.val.val a))

end Langlands.Shimura.CentralSimpleUnitaryData
