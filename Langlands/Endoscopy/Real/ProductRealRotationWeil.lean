import Langlands.Endoscopy.Real.ProductRealRotationGroup
import Langlands.Endoscopy.Real.ProductRealTorusLift

/-! # The simultaneous Weil action on orthogonal planes -/

noncomputable section
set_option autoImplicit false
open Matrix Langlands.QuadraticForm

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean

/-- Group the two axis coordinates of each plane in the order used for induction. -/
def axisPairs (ι : Type*) : (ι × Bool → ℂ) ≃ₗ[ℂ] (ι → ℂ × ℂ) where
  toFun x i := (x (i,false), x (i,true))
  invFun y i := if i.2 then (y i.1).2 else (y i.1).1
  left_inv x := by funext ⟨i,a⟩; cases a <;> rfl
  right_inv y := by funext i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem det_axisForm : (axisForm ι).det = (-1 : ℂ) ^ Fintype.card ι := by
  let S : Matrix Bool Bool ℂ := Matrix.of fun a b => if (!a) = b then 1 else 0
  have hs : S.det = -1 := by
    rw [← det_submatrix_equiv_self finTwoEquiv S, det_fin_two]
    change (0 : ℂ) * 0 - 1 * 1 = -1
    ring
  have ha : axisForm ι = (Matrix.blockDiagonal (fun _ : ι => S)).submatrix
      (Equiv.prodComm ι Bool) (Equiv.prodComm ι Bool) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change (if (i,!a) = (j,b) then (1 : ℂ) else 0) = if i = j then S a b else 0
    simp [S, ← ite_and]
  rw [ha, det_submatrix_equiv_self, det_blockDiagonal]
  simp [hs]

theorem axisForm_mulVec (x : ι × Bool → ℂ) (i : ι × Bool) :
    (axisForm ι *ᵥ x) i = x (oppositeAxis i) := by
  simp [Matrix.mulVec, dotProduct, axisForm]

variable (b : ι → CircleCocycle)

/-- The normalized action. An odd Weil element first swaps the two axes of every plane. -/
def weilMatrix (w : RealWeil) : PlaneMatrix ι :=
  axisDiagonal (fun i => (b i).res w.complexPart) * (if w.parity then axisForm ι else 1)

theorem weilMatrix_action (w : RealWeil) (x : ι × Bool → ℂ) (i : ι) :
    axisPairs ι (weilMatrix b w *ᵥ x) i =
      twoDimensionalAction (b i).res w (axisPairs ι x i) := by
  rw [weilMatrix, ← mulVec_mulVec, twoDimensionalAction_apply,
    CircleCocycle.res_star, CircleCocycle.res_neg_one]
  cases h : w.parity <;>
    simp [axisPairs, axisDiagonal, -mulVec_mulVec, mulVec_diagonal, axisForm_mulVec,
      oppositeAxis, axisValue]

/-- Matrix representation of the common real Weil group on all planes. -/
def weilAction : RealWeil →* PlaneMatrix ι where
  toFun := weilMatrix b
  map_one' := by
    apply Matrix.mulVec_injective
    funext x
    apply (axisPairs ι).injective
    funext i
    rw [weilMatrix_action, map_one, one_mulVec]
    rfl
  map_mul' w v := by
    apply Matrix.mulVec_injective
    funext x
    apply (axisPairs ι).injective
    funext i
    rw [← mulVec_mulVec, weilMatrix_action, weilMatrix_action, weilMatrix_action, map_mul]
    rfl

theorem weilAction_complex (z : ComplexWeil) : weilAction b (RealWeil.ofComplex z) =
    axisDiagonal (fun i => (b i).res z) := by
  change axisDiagonal _ * (if false = true then axisForm ι else 1) = _
  exact mul_one _

theorem weilAction_j : weilAction b RealWeil.j = axisForm ι := by
  change axisDiagonal (fun i => (b i).res 1) * axisForm ι = _
  have h : axisDiagonal (fun _ : ι => 1) = 1 := by
    simp [axisDiagonal, axisValue]
  simp only [map_one, h, one_mul]

theorem continuous_weilAction : Continuous (weilAction b) := by
  have hc : IsClopen {w : RealWeil | w.parity = true} :=
    (isClopen_discrete {true}).preimage RealWeil.continuous_parity
  change Continuous (fun w : RealWeil => axisDiagonal (fun i => (b i).res w.complexPart) *
    (if w.parity then axisForm ι else 1))
  apply Continuous.mul
  · apply Continuous.matrix_diagonal
    apply continuous_pi
    rintro ⟨i,a⟩
    have hi := (b i).res.continuous.comp RealWeil.continuous_complexPart
    cases a
    · exact Units.continuous_val.comp hi
    · exact Units.continuous_val.comp hi.inv
  · exact Continuous.if (by simp [hc.frontier_eq]) continuous_const continuous_const

theorem weilAction_isometry (w : RealWeil) :
    (weilAction b w)ᵀ * axisForm ι * weilAction b w = axisForm ι := by
  change (weilMatrix b w)ᵀ * axisForm ι * weilMatrix b w = _
  rw [weilMatrix, transpose_mul, mul_assoc _ (axisDiagonal _)ᵀ,
    ← mul_assoc _ (axisDiagonal _), mul_assoc _ _ (axisDiagonal _), axisDiagonal_isometry]
  cases w.parity <;> simp [axisForm_symm.eq, axisForm_square]

theorem det_weilAction (w : RealWeil) : (weilAction b w).det =
    (realMark ((-1 : ℤˣ) ^ Fintype.card ι) w : ℂ) := by
  change (weilMatrix b w).det = (RealLine.sign _ w : ℂ)
  rw [weilMatrix, det_mul, axisDiagonal_det, one_mul, RealLine.sign_apply]
  cases w.parity <;> simp [det_axisForm]

variable (u : ι → ℤˣ)

omit [Fintype ι] in
theorem assemble_diagonal (t : ι → ℂˣ) :
    assemble u (axisDiagonal (fun i : Pos u => t i), axisDiagonal (fun i : Neg u => t i)) =
      axisDiagonal t := by
  simp only [assemble, axisDiagonal, fromBlocks_diagonal, submatrix_diagonal_equiv]
  congr 1
  funext i
  obtain ⟨i,rfl⟩ := (blockAxes u).surjective i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  cases i <;> rfl

theorem assemble_weilAction (w : RealWeil) :
    assemble u (weilAction (fun i : Pos u => b i) w, weilAction (fun i : Neg u => b i) w) =
      weilAction b w := by
  change assemble u (weilMatrix _ w, weilMatrix _ w) = weilMatrix b w
  cases h : w.parity with
  | false =>
    simp only [weilMatrix, h, Bool.false_eq_true, ite_false, mul_one]
    exact assemble_diagonal u (fun i => (b i).res w.complexPart)
  | true =>
    simp only [weilMatrix, h, ite_true]
    rw [← assemble_diagonal u (fun i => (b i).res w.complexPart), ← assemble_form u, assemble_mul]
    rfl

theorem weilAction_commutes (w : RealWeil) :
    signElement u * weilAction b w = weilAction b w * signElement u := by
  rw [sign_commute_iff, ← assemble_weilAction b u w, extract_assemble]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
