import Langlands.GroupScheme.Examples.HermitianMatrixDeterminant
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # Recognition of Hermitian adjoints on full matrix rings -/

noncomputable section

set_option autoImplicit false

open MulOpposite
open Langlands.GroupScheme.SU3Root

namespace Langlands.GroupScheme.HermitianMatrix

variable {A : Type*} [CommRing A] {n : ℕ} (c : RingInvolution A)

local notation "M" => Matrix (Fin n) (Fin n) A
local notation "GL" => Matrix.GeneralLinearGroup (Fin n) A

/-- The coefficient adjoint as a ring equivalence to the opposite ring. -/
def adjointRingEquiv : M ≃+* Mᵐᵒᵖ :=
  c.bar.mapMatrix.trans (Matrix.transposeRingEquiv (Fin n) A)

@[simp] theorem adjointRingEquiv_apply (X : M) :
    adjointRingEquiv c X = op (adjoint c X) := rfl

theorem adjoint_scalar (a : A) :
    adjoint c (Matrix.scalar (Fin n) a) = Matrix.scalar (Fin n) (c.bar a) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [adjoint]
  · simp [adjoint, h, Ne.symm h]

/-- Composing compatible adjoints gives a coefficient-linear matrix automorphism. -/
def adjointLinearEquiv (ρ : M ≃+* Mᵐᵒᵖ)
    (hρ : ∀ a : A, ρ (Matrix.scalar (Fin n) a) = op (Matrix.scalar (Fin n) (c.bar a))) :
    M ≃ₐ[A] M where
  __ := RingEquiv.unop ((adjointRingEquiv c).symm.trans ρ)
  commutes' a := by
    change unop (ρ ((adjointRingEquiv c).symm (op (Matrix.scalar (Fin n) a)))) =
      Matrix.scalar (Fin n) a
    have ha : adjointRingEquiv c (Matrix.scalar (Fin n) (c.bar a)) =
        op (Matrix.scalar (Fin n) a) := by
      rw [adjointRingEquiv_apply, adjoint_scalar, c.bar_bar]
    rw [← ha, RingEquiv.symm_apply_apply, hρ, c.bar_bar, unop_op]

theorem adjointLinearEquiv_adjoint (ρ : M ≃+* Mᵐᵒᵖ) (hρ)
    (X : M) : adjointLinearEquiv c ρ hρ (adjoint c X) = unop (ρ X) := by
  change unop (ρ ((adjointRingEquiv c).symm (op (adjoint c X)))) = _
  rw [← adjointRingEquiv_apply, RingEquiv.symm_apply_apply]

private theorem adjointUnit_scalar (a : Aˣ) :
    adjointUnit c (Matrix.GeneralLinearGroup.scalar (Fin n) a) =
      Matrix.GeneralLinearGroup.scalar (Fin n) (Units.map c.bar.toMonoidHom a) :=
  Units.ext (adjoint_scalar c (a : A))

/-- An involutive conjugate of the adjoint has a Hermitian Gram unit whenever
Artin's unit construction is available in the coefficient ring. -/
theorem exists_hermitian_form_of_involutive_conjugate_adjoint [Nonempty (Fin n)]
    (hArtin : ∀ w : Aˣ, ∃ y : A, IsUnit (y + (w : A) * c.bar y))
    (ρ : M → M) (hρinv : Function.Involutive ρ) (U : GL)
    (hρ : ∀ X : M, ρ X = (U : M) * adjoint c X * (↑U⁻¹ : M)) :
    ∃ H : Form c (Fin n), ∀ X : M,
      ρ X = (↑H.gram⁻¹ : M) * adjoint c X * (H.gram : M) := by
  let θ := adjointUnit c (n := n)
  let scalar := Matrix.GeneralLinearGroup.scalar (R := A) (Fin n)
  let ρu (g : GL) : GL := U * θ g * U⁻¹
  have hρu (g : GL) : (ρu g : M) = ρ (g : M) := (hρ (g : M)).symm
  have hρu_inv (g : GL) : ρu (ρu g) = g := by
    apply Units.ext
    rw [hρu, hρu, hρinv]
  let D := U * (θ U)⁻¹
  have hD (g : GL) : D * g * D⁻¹ = g := by
    calc
      _ = ρu (ρu g) := by
        dsimp only [ρu, θ, D]
        rw [adjointUnit_mul, adjointUnit_mul, adjointUnit_inv, adjointUnit_adjointUnit]
        group
      _ = g := hρu_inv g
  have hDc : D ∈ Subgroup.center GL := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have he := congrArg (fun Z : GL => Z * D) (hD g)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using he.symm
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hDc
  obtain ⟨a, ha⟩ := hDc
  let J := U⁻¹
  have hJ : θ J = scalar a * J := by
    calc
      _ = J * D := by
        change adjointUnit c U⁻¹ = U⁻¹ * (U * (adjointUnit c U)⁻¹)
        rw [adjointUnit_inv, ← mul_assoc, inv_mul_cancel, one_mul]
      _ = _ := by
        rw [← ha]
        exact (Matrix.GeneralLinearGroup.scalar_commute a J).symm
  have hθ (b : Aˣ) : θ (scalar b) = scalar (Units.map c.bar.toMonoidHom b) :=
    adjointUnit_scalar c b
  have ha_norm : c.bar (a : A) * (a : A) = 1 := by
    have h := congrArg θ hJ
    change θ (θ J) = adjointUnit c (scalar a * J) at h
    rw [show θ (θ J) = J from adjointUnit_adjointUnit c J, adjointUnit_mul] at h
    change J = θ J * θ (scalar a) at h
    rw [hJ, hθ] at h
    have hh : scalar a * scalar (Units.map c.bar.toMonoidHom a) = 1 := by
      apply mul_right_cancel (b := J)
      calc
        _ = (scalar a * J) * scalar (Units.map c.bar.toMonoidHom a) := by
          rw [mul_assoc, mul_assoc, Matrix.GeneralLinearGroup.scalar_commute _ J]
        _ = J := h.symm
        _ = 1 * J := (one_mul J).symm
    have hh' := congrArg Units.val hh
    change Matrix.scalar (Fin n) (a : A) * Matrix.scalar (Fin n) (c.bar a) =
      (1 : M) at hh'
    rw [← map_mul, ← map_one (Matrix.scalar (Fin n) : A →+* M)] at hh'
    exact (mul_comm _ _).trans (Matrix.scalar_inj.mp hh')
  obtain ⟨y, hy⟩ := hArtin a
  let b := hy.unit
  have hb : (b : A) = y + (a : A) * c.bar y := hy.unit_spec
  have hab : a * Units.map c.bar.toMonoidHom b = b := by
    apply Units.ext
    change (a : A) * c.bar (b : A) = (b : A)
    rw [hb, map_add, map_mul, c.bar_bar]
    calc
      _ = (a : A) * c.bar y + (c.bar (a : A) * (a : A)) * y := by ring
      _ = _ := by rw [ha_norm, one_mul, add_comm]
  let H : GL := scalar b * J
  have hH : θ H = H := by
    change adjointUnit c (scalar b * J) = scalar b * J
    rw [adjointUnit_mul]
    change θ J * θ (scalar b) = _
    rw [hJ, hθ, mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute _ J,
      ← mul_assoc, ← map_mul, hab]
  refine ⟨⟨H, congrArg Units.val hH⟩, fun X => ?_⟩
  have hcomm : (scalar b : M) * adjoint c X = adjoint c X * (scalar b : M) :=
    Matrix.scalar_comm (b : A) (Commute.all _) (adjoint c X)
  change ρ X = (↑((scalar b * U⁻¹)⁻¹) : M) * adjoint c X * (↑(scalar b * J) : M)
  rw [hρ, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
  symm
  calc
    _ = (U : M) * (((↑(scalar b)⁻¹ : M) * (adjoint c X * (scalar b : M))) * (J : M)) := by
      simp only [mul_assoc]
    _ = _ := by
      rw [← hcomm, ← mul_assoc (↑(scalar b)⁻¹ : M), ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul, mul_assoc]

end Langlands.GroupScheme.HermitianMatrix
