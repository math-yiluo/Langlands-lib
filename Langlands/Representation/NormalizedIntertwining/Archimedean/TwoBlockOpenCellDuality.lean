import Langlands.Global.Factors.ArchimedeanTwoBlockOpenCell
import Langlands.Group.GL.Maps

/-!
# Inverse transpose on the two-block open cell

After exchanging the two sets of block indices, inverse transpose maps the
upper parabolic to the upper parabolic and the lower rectangular coordinate
to its negative transpose.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Matrix
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell

variable {K : Type} [RCLike K] {r t : ℕ}

private def flipIndex (r t : ℕ) : Fin (t + r + 2) ≃ Fin (r + t + 2) :=
  (blockEquiv t r).symm.trans ((Equiv.sumComm _ _).trans (blockEquiv r t))

/-- Inverse transpose after putting the exchanged block indices back in the original order. -/
def twoBlockDuality (K : Type) [RCLike K] (r t : ℕ) :
    GeneralLinear (t + r + 2) K ≃* GeneralLinear (r + t + 2) K :=
  (GeneralLinear.reindex (flipIndex r t)).trans (inverseTranspose (r + t + 2) K)

private theorem flipIndex_symm_blockEquiv (a : Fin (r + 1) ⊕ Fin (t + 1)) :
    (flipIndex r t).symm (blockEquiv r t a) = blockEquiv t r a.swap := by
  cases a <;> simp [flipIndex]

private theorem duality_entry (g : GeneralLinear (t + r + 2) K)
    (a b : Fin (r + 1) ⊕ Fin (t + 1)) :
    twoBlockDuality K r t g (blockEquiv r t a) (blockEquiv r t b) =
      g⁻¹ (blockEquiv t r b.swap) (blockEquiv t r a.swap) := by
  change g⁻¹ ((flipIndex r t).symm (blockEquiv r t b))
    ((flipIndex r t).symm (blockEquiv r t a)) = _
  rw [flipIndex_symm_blockEquiv, flipIndex_symm_blockEquiv]

/-- The upper parabolic is preserved with the order of its blocks exchanged. -/
def twoBlockDualParabolic (b : (blockShape t r).parabolic K) :
    (blockShape r t).parabolic K :=
  ⟨twoBlockDuality K r t b.val, by
    rw [OpenCell.mem_parabolic_iff]
    intro i j
    rw [duality_entry]
    exact (OpenCell.mem_parabolic_iff (b⁻¹).val).mp (b⁻¹).2 j i⟩

private theorem dualLevi₁ (b : (blockShape t r).parabolic K) :
    levi₁ ((blockShape r t).leviProjection K (twoBlockDualParabolic b)) =
      inverseTranspose (r + 1) K (levi₂ ((blockShape t r).leviProjection K b)) := by
  apply Units.ext
  ext i j
  simp only [levi₁, levi₂, BlockShape.leviProjection_apply, blockShape_index_zero,
    inverseTranspose_entry, twoBlockDualParabolic, duality_entry, Sum.swap_inl]
  have h := BlockShape.leviProjection_apply (blockShape t r) K (b⁻¹) (1 : Fin 2) j i
  rw [blockShape_index_one, blockShape_index_one] at h
  exact h.symm.trans (congrArg (fun m : (blockShape t r).Levi K => m (1 : Fin 2) j i)
    (map_inv ((blockShape t r).leviProjection K) b))

private theorem dualLevi₂ (b : (blockShape t r).parabolic K) :
    levi₂ ((blockShape r t).leviProjection K (twoBlockDualParabolic b)) =
      inverseTranspose (t + 1) K (levi₁ ((blockShape t r).leviProjection K b)) := by
  apply Units.ext
  ext i j
  simp only [levi₁, levi₂, BlockShape.leviProjection_apply, blockShape_index_one,
    inverseTranspose_entry, twoBlockDualParabolic, duality_entry, Sum.swap_inr]
  have h := BlockShape.leviProjection_apply (blockShape t r) K (b⁻¹) (0 : Fin 2) j i
  rw [blockShape_index_zero, blockShape_index_zero] at h
  exact h.symm.trans (congrArg (fun m : (blockShape t r).Levi K => m (0 : Fin 2) j i)
    (map_inv ((blockShape t r).leviProjection K) b))

private theorem determinant_inverseTranspose {n : ℕ} (g : GeneralLinear n K) :
    determinant (inverseTranspose n K g) = (determinant g)⁻¹ := by
  rw [← map_inv]
  apply Units.ext
  exact Matrix.det_transpose (g⁻¹ : GeneralLinear n K).val

private theorem lowerUnipotent_inv (X : Matrix (Fin (r + 1)) (Fin (t + 1)) K) :
    (lowerUnipotent X : GeneralLinear (t + r + 2) K)⁻¹ = lowerUnipotent (-X) := by
  apply Units.ext
  rfl

private theorem duality_lowerUnipotent (X : Matrix (Fin (r + 1)) (Fin (t + 1)) K) :
    twoBlockDuality K r t (lowerUnipotent X) = lowerUnipotent (-X.transpose) := by
  apply Units.ext
  apply eq_of_submatrix_eq (blockEquiv r t) (blockEquiv r t)
  rw [lowerUnipotent_submatrix]
  ext a b
  change twoBlockDuality K r t (lowerUnipotent X) (blockEquiv r t a) (blockEquiv r t b) = _
  rw [duality_entry, lowerUnipotent_inv]
  have h := congrFun (congrFun (lowerUnipotent_submatrix (-X)) b.swap) a.swap
  simp only [Matrix.submatrix_apply] at h
  rw [h]
  cases a <;> cases b <;> simp [Matrix.one_apply, eq_comm]

/-- Right translation that absorbs the two Weyl factors when passing to inverse transpose. -/
def twoBlockDualRightArgument (g : GeneralLinear (r + t + 2) K) :
    GeneralLinear (t + r + 2) K :=
  (openCellWeyl K t r)⁻¹ * (twoBlockDuality K r t).symm (openCellWeyl K r t * g)

/-- The diagonal determinants and rectangular coordinates of the exchanged open cell. -/
def TwoBlockOpenCellDualityFor (K : Type) [RCLike K] : Prop :=
  ∀ r t : ℕ,
    (∀ b : (blockShape t r).parabolic K,
      determinant (levi₁ ((blockShape r t).leviProjection K (twoBlockDualParabolic b))) =
        (determinant (levi₂ ((blockShape t r).leviProjection K b)))⁻¹ ∧
      determinant (levi₂ ((blockShape r t).leviProjection K (twoBlockDualParabolic b))) =
        (determinant (levi₁ ((blockShape t r).leviProjection K b)))⁻¹) ∧
    (∀ (g : GeneralLinear (r + t + 2) K) (X : Matrix (Fin (r + 1)) (Fin (t + 1)) K),
      twoBlockDuality K r t
          (openCellWeyl K t r * openCellUnipotent K t r X * twoBlockDualRightArgument g) =
        openCellWeyl K r t * openCellUnipotent K r t (-X.transpose) * g)

theorem twoBlockOpenCellDuality : TwoBlockOpenCellDualityFor K := by
  intro r t
  refine ⟨fun b => ⟨?_, ?_⟩, fun g X => ?_⟩
  · rw [dualLevi₁, determinant_inverseTranspose]
  · rw [dualLevi₂, determinant_inverseTranspose]
  · have hW : openCellWeyl K t r * twoBlockDualRightArgument g =
        (twoBlockDuality K r t).symm (openCellWeyl K r t * g) := by
      simp [twoBlockDualRightArgument]
    simp only [openCellWeyl_mul_openCellUnipotent, mul_assoc, hW, map_mul, duality_lowerUnipotent,
      MulEquiv.apply_symm_apply]

end Langlands.NormalizedIntertwining.Archimedean
