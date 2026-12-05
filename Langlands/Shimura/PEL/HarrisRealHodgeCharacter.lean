import Langlands.Algebra.MatrixProductModuleCharacters
import Langlands.Shimura.PEL.RegularHodgeReal
import Langlands.Shimura.Unitary.ComplexMatrixSplitting
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # The real regular complex structure from the Harris determinant -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.RegularHodge

variable {A : Type*} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "BC" => (ℂ ⊗[ℝ] B)

/-- The character of the actual regular Hodge module is linear on the
complexified original algebra. -/
def traceCharacter (h : ℂ →ₐ[ℝ] B) : BC →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ (submodule h)).comp (leftAction h).toLinearMap

private theorem traceCharacter_eq_neg_nextCoeff (h : ℂ →ₐ[ℝ] B) (a : BC) :
    traceCharacter h a = -(charpoly h a).nextCoeff := by
  let b := Module.finBasis ℂ (submodule h)
  change LinearMap.trace ℂ (submodule h) (leftAction h a) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace_eq_neg_charpoly_nextCoeff]
  rw [charpoly, LinearMap.charpoly_toMatrix]

/-- Equality of the rational determinant tests gives equality of the
characters on the entire complex tensor algebra. -/
theorem traceCharacter_eq_of_charpoly (h h₀ : ℂ →ₐ[ℝ] B)
    (H : ∀ a : A, charpoly h ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a)) =
      charpoly h₀ ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a))) :
    traceCharacter h = traceCharacter h₀ := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
    have hz : z ⊗ₜ[ℝ] x = z • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, map_smul]
    clear hz
    congr 1
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul r a =>
      have hr : (1 : ℂ) ⊗ₜ[ℝ] (r ⊗ₜ[ℚ] a) =
          (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a)) := by
        calc
          _ = (1 : ℂ) ⊗ₜ[ℝ] (r • ((1 : ℝ) ⊗ₜ[ℚ] a)) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          _ = _ := by
            rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one,
              TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul, map_smul, traceCharacter_eq_neg_nextCoeff,
        traceCharacter_eq_neg_nextCoeff, H]

end Langlands.Shimura.RegularHodge

namespace Langlands.Shimura.CentralSimpleUnitaryData

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "BC" => (ℂ ⊗[ℝ] B)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => (E →+* ℝ)
set_option quotPrecheck false in
local notation "h₀" => (D.realPositiveKottwitzHom C).val.hom

/-- Combine the two complex matrix factors at each real place into one
indexed product of matrix algebras. -/
def harrisComplexMatrixProduct : BC ≃ₐ[ℂ] ((J × Bool) → M) := by
  let f : (J → M × M) →ₐ[ℂ] ((J × Bool) → M) :=
    { toFun := fun x j => if j.2 then (x j.1).2 else (x j.1).1
      map_one' := by funext ⟨j, b⟩; cases b <;> rfl
      map_zero' := by funext ⟨j, b⟩; cases b <;> rfl
      map_mul' := by intro x y; funext ⟨j, b⟩; cases b <;> rfl
      map_add' := by intro x y; funext ⟨j, b⟩; cases b <;> rfl
      commutes' := by intro z; funext ⟨j, b⟩; cases b <;> rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      funext j
      exact Prod.ext (congrFun he (j, false)) (congrFun he (j, true))
    · intro x
      refine ⟨fun j => (x (j, false), x (j, true)), ?_⟩
      funext ⟨j, b⟩
      cases b <;> rfl
  exact (C.iteratedComplexMatrixEquiv D.totallyRealBasis).trans (AlgEquiv.ofBijective f hf)

omit [IsScalarTower ℚ F A] in
/-- Any regular Hodge complex structure satisfying the original Harris
rational determinant has a conjugating unit to the reference structure. -/
theorem exists_harrisHodgeConjugatingUnit (h : ℂ →ₐ[ℝ] B)
    (H : ∀ a : A, RegularHodge.charpoly h ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a)) =
      D.kottwitzHodgeCharpoly C a) :
    ∃ x : Bˣ, h Complex.I * (x : B) = (x : B) * h₀ Complex.I := by
  classical
  let e := D.harrisComplexMatrixProduct C
  let ρ := (RegularHodge.leftAction h).comp e.symm.toAlgHom
  let τ := (RegularHodge.leftAction h₀).comp e.symm.toAlgHom
  let j₀ : Fin n := ⟨0, lt_trans Nat.zero_lt_one D.rank_gt_one⟩
  have hc := RegularHodge.traceCharacter_eq_of_charpoly h h₀ H
  obtain ⟨f, hf⟩ := Langlands.Algebra.exists_matrixProductEquiv_of_trace_eq ρ j₀ τ
    (fun a => DFunLike.congr_fun hc (e.symm a))
  refine RegularHodge.exists_conjugating_unit_of_hodgeEquiv h f (fun a x => ?_)
  have he := hf (e ((1 : ℂ) ⊗ₜ[ℝ] a)) x
  change f (RegularHodge.leftAction h (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] a))) x) =
    RegularHodge.leftAction h₀ (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] a))) (f x) at he
  rwa [e.symm_apply_apply] at he

end Langlands.Shimura.CentralSimpleUnitaryData
