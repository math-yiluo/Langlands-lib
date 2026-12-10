import Langlands.Global.Factors.ArchimedeanTwoBlockOpenCell
import Langlands.Group.GL.BlockDeterminant
import Langlands.Representation.GodementJacquet.RowFrameCoordinates

/-!
# Lower row covariance for two determinant characters

After division by the first determinant character on the ambient group,
the scalar transformation law is determined by the change of lower row basis.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.GodementJacquet
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell

variable {K : Type} [RCLike K]

local notation "G[" r "," t "]" => Langlands.GeneralLinear (r + t + 2) K
local notation "B[" r "," t "]" => blockShape r t

/-- Identify the ambient rank with the sum of the two indicated block sizes. -/
def twoBlockRowIndex (r t : ℕ) : Fin (r + t + 2) ≃ Fin ((r + 1) + (t + 1)) :=
  finCongr (by omega)

/-- The lower row projection in consecutive block coordinates. -/
def twoBlockRowProjection {r t : ℕ} (g : G[r,t]) :
    Matrix (Fin (t + 1)) (Fin ((r + 1) + (t + 1))) K :=
  trailingBlockRows (GeneralLinear.reindex (twoBlockRowIndex r t) g).val

private theorem rowProjection_left {r t : ℕ} (g : G[r,t])
    (i : Fin (t + 1)) (j : Fin (r + 1)) :
    twoBlockRowProjection g i (j.castAdd (t + 1)) =
      g (blockEquiv r t (Sum.inr i)) (blockEquiv r t (Sum.inl j)) := by
  rfl

private theorem rowProjection_right {r t : ℕ} (g : G[r,t])
    (i j : Fin (t + 1)) :
    twoBlockRowProjection g i (j.natAdd (r + 1)) =
      g (blockEquiv r t (Sum.inr i)) (blockEquiv r t (Sum.inr j)) := by
  rfl

/-- Remove the first block's determinant character on the entire group. -/
def removeLeadingDeterminant {r t : ℕ} (α : Kˣ →* ℂˣ) (f : G[r,t] → ℂ) (g : G[r,t]) : ℂ :=
  f g / (α (determinant g) : ℂ)

variable (K) in
/-- The stripped section transforms by the quotient character on the lower row basis. -/
def TwoBlockRowCovarianceFor : Prop :=
  ∀ (r t : ℕ) (α β : Kˣ →* ℂˣ) (f : G[r,t] → ℂ),
    (∀ (p : B[r,t].parabolic K) (g : G[r,t]), f (p.val * g) =
      (α (determinant (B[r,t].leviProjection K p (0 : Fin 2))) : ℂ) *
        (β (determinant (B[r,t].leviProjection K p (1 : Fin 2))) : ℂ) * f g) →
    ∀ (A : Langlands.GeneralLinear (t + 1) K) (g h : G[r,t]),
      twoBlockRowProjection h = A.val * twoBlockRowProjection g →
      removeLeadingDeterminant α f h =
        ((β (determinant A) : ℂ) / (α (determinant A) : ℂ)) * removeLeadingDeterminant α f g

theorem twoBlockRowCovariance : TwoBlockRowCovarianceFor K := by
  intro r t α β f hf A g h hrows
  let e := GeneralLinear.reindex (R := K) (twoBlockRowIndex r t)
  let q := h * g⁻¹
  have hqrows : twoBlockRowProjection q = A.val * twoBlockRowProjection 1 := by
    change trailingBlockRows (e (h * g⁻¹)).val = A.val * trailingBlockRows (e 1).val
    rw [map_mul, Units.val_mul, trailingBlockRows_mul]
    change twoBlockRowProjection h * (e g⁻¹).val = _
    rw [hrows, Matrix.mul_assoc]
    change A.val * (trailingBlockRows (e g).val * (e g⁻¹).val) = _
    rw [← trailingBlockRows_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel]
  have hleft (i : Fin (t + 1)) (j : Fin (r + 1)) :
      twoBlockRowProjection (1 : G[r,t]) i (j.castAdd (t + 1)) = 0 := by
    rw [rowProjection_left]
    change (1 : Matrix _ _ K) _ _ = 0
    apply Matrix.one_apply_ne
    intro he
    have hv := congrArg Fin.val he
    simp only [blockEquiv_inr_val, blockEquiv_inl_val] at hv
    omega
  have hright (i j : Fin (t + 1)) :
      twoBlockRowProjection (1 : G[r,t]) i (j.natAdd (r + 1)) =
        (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) K) i j := by
    rw [rowProjection_right]
    change (1 : Matrix _ _ K) _ _ = _
    simp [Matrix.one_apply]
  have hq : q ∈ B[r,t].parabolic K := by
    rw [mem_parabolic_iff]
    intro i j
    rw [← rowProjection_left, hqrows, Matrix.mul_apply]
    simp only [hleft, mul_zero, Finset.sum_const_zero]
  let p : B[r,t].parabolic K := ⟨q, hq⟩
  have hA : B[r,t].leviProjection K p (1 : Fin 2) = A := by
    apply Units.ext
    ext i j
    rw [BlockShape.leviProjection_apply, blockShape_index_one, blockShape_index_one]
    change q (blockEquiv r t (Sum.inr i)) (blockEquiv r t (Sum.inr j)) = _
    rw [← rowProjection_right, hqrows]
    calc
      _ = (A.val * (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) K)) i j := by
        simp only [Matrix.mul_apply, hright]
      _ = _ := by rw [Matrix.mul_one]
  have hp : p.val * g = h := by
    change h * g⁻¹ * g = h
    rw [inv_mul_cancel_right]
  have hdet : determinant p.val =
      determinant (B[r,t].leviProjection K p (0 : Fin 2)) * determinant A := by
    rw [determinant_blockParabolic]
    change (∏ i : Fin 2, determinant (B[r,t].leviProjection K p i)) = _
    rw [Fin.prod_univ_two, hA]
    rfl
  rw [← hp, removeLeadingDeterminant, hf, hA, map_mul determinant, hdet]
  simp only [map_mul, Units.val_mul, removeLeadingDeterminant]
  field_simp [Units.ne_zero]
  exact mul_comm _ _

end Langlands.NormalizedIntertwining.Archimedean
