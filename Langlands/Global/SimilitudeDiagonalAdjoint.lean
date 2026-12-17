import Langlands.Global.HermitianMatrixDiagonal
import Mathlib.Algebra.Ring.Action.ConjAct

/-! # Diagonal representatives of rational adjoints -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Langlands.Shimura.AlgebraInvolution
open Matrix
variable {B : Type} [Ring B] [Algebra ℚ B] {σ τ : AlgebraInvolution ℚ B}

theorem IsSecondKind.twist (hσ : σ.IsSecondKind) (u : Bˣ) (hu : σ (u:B) = u) :
    (σ.hermitianTwist u hu).IsSecondKind := by
  obtain ⟨z,hz,hn⟩ := hσ
  refine ⟨z,hz,?_⟩
  change ((σ.hermitianTwist u hu).centerRestriction ⟨z,hz⟩ : B) ≠ z
  rw [centerRestriction_hermitianTwist]
  exact hn

variable {D ι : Type} [DivisionRing D] [Algebra ℚ D] [Fintype ι] [DecidableEq ι]
   {θ : AlgebraInvolution ℚ D} {e f : B ≃ₐ[ℚ] Matrix ι ι D} {g : (Matrix ι ι D)ˣ}
local notation "M" => Matrix ι ι D
local notation "S" => θ.matrixStar ι

/-- Diagonal Gram matrix with specified invertible coefficients. -/
def diagonalGramUnit (d : ι → Dˣ) : Mˣ where
  val := diagonal fun i => (d i : D)
  inv := diagonal fun i => (↑(d i)⁻¹ : D)
  val_inv := by rw [diagonal_mul_diagonal]; simp
  inv_val := by rw [diagonal_mul_diagonal]; simp

omit [Algebra ℚ D] in
@[simp] theorem diagonalGramUnit_val (d : ι → Dˣ) :
    (diagonalGramUnit d : M) = diagonal fun i => (d i : D) := rfl

theorem matrixStar_diagonalGramUnit (d : ι → Dˣ) (hd : ∀ i, θ (d i : D) = d i) :
    (S) (diagonalGramUnit d) = (diagonalGramUnit d : M) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [hd]
  · simp [h, Ne.symm h]

namespace IsMatrixAdjoint
variable (h : IsMatrixAdjoint σ θ e g)
include h

/-- Changing the matrix chart conjugates the action and acts by congruence
on the Gram matrix. -/
theorem exists_diagonal :
    ∃ (f : B ≃ₐ[ℚ] M) (d : ι → Dˣ), (∀ i, θ (d i : D) = d i) ∧
      IsMatrixAdjoint σ θ f (diagonalGramUnit d) := by
  obtain ⟨P,d,hd,he⟩ := θ.exists_gramCongruence_diagonal g.isUnit h.hermitian
  let f := e.trans (MulSemiringAction.toAlgEquiv ℚ M (ConjAct.toConjAct P⁻¹))
  have hf (x : B) : (P:M) * f x = e x * (P:M) := by
    change (P:M) * ((↑P⁻¹:M) * e x * (↑P⁻¹⁻¹:M)) = _
    rw [inv_inv, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨f,d,hd,matrixStar_diagonalGramUnit d hd,?_⟩
  intro x
  rw [diagonalGramUnit_val, ← he]
  have hs : (S) (f x) * (S) P = (S) P * (S) (e x) := by
    rw [← apply_mul, hf, apply_mul]
  unfold gramCongruence
  rw [← mul_assoc, ← mul_assoc, hs, mul_assoc _ _ (g:M), h.adjoint, ← mul_assoc,
    mul_assoc _ (e (σ x)), ← hf, ← mul_assoc]

/-- A new hermitian Gram matrix in the same chart is obtained by a
symmetric twist. The twisting unit maps to the right quotient of the
Gram matrices. -/
theorem exists_twist (g' : Mˣ) (hh : (S) (g' : M) = g') :
    ∃ (u : Bˣ) (hu : σ (u:B) = u), e (u:B) = (↑g⁻¹ : M) * g' ∧
      IsMatrixAdjoint (σ.hermitianTwist u hu) θ e g' := by
  let u := Units.map e.symm.toAlgHom.toMonoidHom (g⁻¹ * g')
  have he : e (u:B) = (↑g⁻¹ : M) * g' := e.apply_symm_apply _
  have hu : (g:M) * e (u:B) = g' := by rw [he,← mul_assoc,Units.mul_inv,one_mul]
  have hs : σ (u:B) = u := by
    apply e.injective
    apply (Units.mul_right_inj g).mp
    rw [← h.adjoint, ← h.hermitian, ← apply_mul, h.hermitian, hu, hh]
  refine ⟨u,hs,he,?_⟩
  have heq : g * Units.map e.toAlgHom.toMonoidHom u = g' := Units.ext hu
  rw [← heq]
  exact h.twist u hs

/-- Two rational involutions represented by the same Gram matrix in
possibly different charts are intertwined by the change of chart. -/
theorem intertwines (h' : IsMatrixAdjoint τ θ f g) (x : B) :
    (e.trans f.symm) (σ x) = τ ((e.trans f.symm) x) := by
  apply f.injective
  apply (Units.mul_right_inj g).mp
  rw [← h'.adjoint, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    f.apply_symm_apply, f.apply_symm_apply, h.adjoint]

end IsMatrixAdjoint
end Langlands.Shimura.AlgebraInvolution
