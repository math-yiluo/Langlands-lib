import Langlands.Algebra.RosatiSymmetricQuotient
import Mathlib.LinearAlgebra.BilinearMap

/-! # Transport of Rosati forms along an equivariant linear equivalence -/

set_option autoImplicit false

namespace Langlands.Algebra.RosatiSymmetric

variable {k V W D I J : Type*} [CommRing k] [Star D]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup I] [Module k I] [AddCommGroup J] [Module k J]
  (ρ : D → Module.End k V) (σ : D → Module.End k W)

/-- Pull back a form along an equivariant linear map in both entries. -/
def pullbackForms (e : V →ₗ[k] W) (he : ∀ a x, e (ρ a x) = σ a (e x))
    (b : forms σ (I := I)) : forms ρ (I := I) :=
  ⟨b.val.compl₁₂ e e,
    ⟨fun x y => b.property.1 (e x) (e y), fun a x y => by
      change b.val (e (ρ a x)) (e y) = b.val (e x) (e (ρ (star a) y))
      rw [he, he]
      exact b.property.2 a (e x) (e y)⟩⟩

variable (e : V ≃ₗ[k] W) (he : ∀ a x, e (ρ a x) = σ a (e x))

include he in
private theorem inverse_equivariant (a : D) (x : W) : e.symm (σ a x) = ρ a (e.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

/-- The form spaces of equivalent representations agree naturally in the coefficients. -/
def formsCongr : forms ρ (I := I) ≃ forms σ (I := I) where
  toFun := pullbackForms σ ρ e.symm.toLinearMap (inverse_equivariant ρ σ e he)
  invFun := pullbackForms ρ σ e.toLinearMap he
  left_inv b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change b.val (e.symm (e x)) (e.symm (e y)) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change b.val (e (e.symm x)) (e (e.symm y)) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]

@[simp] theorem formsCongr_apply (b : forms ρ (I := I)) (x y : W) :
    (formsCongr ρ σ e he b).val x y = b.val (e.symm x) (e.symm y) := rfl

/-- Applying a coefficient map commutes with the equivariant transport. -/
theorem formsCongr_mapCoefficients (φ : I →ₗ[k] J) (b : forms ρ (I := I)) :
    formsCongr ρ σ e he (mapCoefficients ρ φ b) = mapCoefficients σ φ (formsCongr ρ σ e he b) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

end Langlands.Algebra.RosatiSymmetric
