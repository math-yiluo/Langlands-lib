import Langlands.Shimura.Unitary.HarrisPolynomialCoefficient
import Langlands.Shimura.Unitary.HarrisCompactPolynomialEvaluation

/-! # The polynomial model with finite-dimensional Harris coefficients -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean Langlands.Archimedean.BGChase
open Langlands.Archimedean.RankOneQuadric MvPolynomial UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] {d : I} {r : ℕ}
  {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : harrisWittLevi d r →ₗ⁅ℂ⁆ Module.End ℂ E}
  {τ : Representation ℂ (Matrix.unitaryGroup (Fin r) ℂ) E}

local notation "J" => Fin (r + 1)
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "N" => harrisWittPositive d r
local notation "K" => Matrix.unitaryGroup J ℂ
local notation "P" => MvPolynomial (J ⊕ J) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ

namespace HarrisPolynomialCoefficient

variable (C : HarrisPolynomialCoefficient d r σ τ)

/-- The Lie action on the tensor product of scalar polynomials and the
finite-dimensional coefficient space. -/
def polynomialLie : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (P ⊗[ℂ] C.Space) :=
  tensorLie (harrisScalarPolynomialLie d r C.parameter) C.lie

/-- Evaluate the polynomial factor at the indicated coordinates. -/
def polynomialEvalAt (x : J ⊕ J → ℂ) : P ⊗[ℂ] C.Space →ₗ[ℂ] C.Space :=
  (TensorProduct.lid ℂ C.Space).toLinearMap.comp (LinearMap.rTensor C.Space (aeval x).toLinearMap)

@[simp] theorem polynomialEvalAt_tmul (x : J ⊕ J → ℂ) (p : P) (v : C.Space) :
    C.polynomialEvalAt x (p ⊗ₜ[ℂ] v) = aeval x p • v := rfl

/-- The inducing quotient map from polynomial evaluation at the basepoint. -/
def polynomialProject : P ⊗[ℂ] C.Space →ₗ[ℂ] E :=
  C.project.comp (C.polynomialEvalAt (harrisProjectiveBasepoint r))

theorem polynomialProject_tmul (p : P) (v : C.Space) :
    C.polynomialProject (p ⊗ₜ[ℂ] v) = harrisScalarPolynomialEval r p • C.project v := by
  simp only [polynomialProject, LinearMap.comp_apply, polynomialEvalAt_tmul, map_smul]
  rfl

theorem polynomialProject_levi (X : 𝔩) (z : P ⊗[ℂ] C.Space) :
    C.polynomialProject (C.polynomialLie X z) = σ X (C.polynomialProject z) := by
  induction z using TensorProduct.inductionOn with
  | tmul p v =>
    simp only [polynomialLie, tensorLie_tmul, map_add, polynomialProject_tmul,
      harrisScalarPolynomialEval_levi, map_smul, ← C.project_levi X v, smul_add, smul_smul]
    rw [mul_comm (harrisWittScalarParameter d r C.parameter X) (harrisScalarPolynomialEval r p)]
  | add z z' hz hz' => simp only [map_add, hz, hz']

theorem polynomialProject_positive (X : N) (z : P ⊗[ℂ] C.Space) :
    C.polynomialProject (C.polynomialLie X z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul p v =>
    simp only [polynomialLie, tensorLie_tmul, map_add, polynomialProject_tmul,
      harrisScalarPolynomialEval_positive, C.project_positive, zero_smul, smul_zero, add_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz', add_zero]

/-- Transfer the tensor polynomial model to parabolic coinduction. -/
def polynomialCoinduction : P ⊗[ℂ] C.Space →ₗ[ℂ] parabolicCoinduction (𝔩).incl N σ :=
  toParabolicCoinduction (𝔩).incl N σ C.polynomialLie C.polynomialProject
    C.polynomialProject_levi C.polynomialProject_positive

theorem polynomial_moduleFinite :
    letI := representationModule C.polynomialLie
    Module.Finite (U 𝔤) (P ⊗[ℂ] C.Space) :=
  moduleFinite_tensorLie (harrisScalarPolynomialLie d r C.parameter) C.lie
    (harrisScalarPolynomial_moduleFinite d r C.parameter)

/-- Evaluate a tensor polynomial on the positive compact group by evaluating
its coordinates and applying the compact action to its coefficient. -/
def compactPolynomialEval (k : K) : P ⊗[ℂ] C.Space →ₗ[ℂ] E :=
  (C.project.comp (C.compact k)).comp (C.polynomialEvalAt (compactOrbitCoordinates 0 k))

theorem compactPolynomialEval_tmul (k : K) (p : P) (v : C.Space) :
    C.compactPolynomialEval k (p ⊗ₜ[ℂ] v) =
      aeval (compactOrbitCoordinates 0 k) p • C.project (C.compact k v) := by
  simp only [compactPolynomialEval, LinearMap.comp_apply, polynomialEvalAt_tmul, map_smul]

@[simp] theorem compactPolynomialEval_one : C.compactPolynomialEval 1 = C.polynomialProject := by
  simp only [compactPolynomialEval, map_one, Module.End.one_eq_id, LinearMap.comp_id,
    compactOrbitCoordinates_one, polynomialProject, harrisProjectiveBasepoint]

end HarrisPolynomialCoefficient

end Langlands.Shimura
