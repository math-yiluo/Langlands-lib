import Langlands.Shimura.PEL.HarrisKottwitzVirtualCyclicUnits
import Langlands.Shimura.PEL.HarrisKottwitzVirtualReturnedFrame
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormDescent

/-! # Frobenius fixes the unit comparing two pairings -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
open scoped TensorProduct
open AlgebraInvolution (changeCoefficients changeCoefficients_tmul)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J V F : Type} [Field J] [Algebra ℚ J] [Ring V] [Algebra J V] [Ring F] [Algebra ℚ F]
    (w : Vˣ) (j : J ⊗[ℚ] F →ₐ[J] V)

/-- Right action in the original coordinates of a frame transported by a unit. -/
def translatedAction (b : J ⊗[ℚ] F) (x : V) : V := x * w.val * j b * w.inv

variable {L S : Type} [Field L] [Algebra J L] [AddCommGroup S] [Module L S]
    {η : V →ₗ[J] Module.Dual L S}

/-- Intertwining in the rational coordinates gives the action on the original frame. -/
theorem translatedAction_apply (a : F) (P : S → S)
    (hr : ∀ x z, returned w η (x * j (1 ⊗ₜ[ℚ] a)) z = returned w η x (P z)) (x : V) (z : S) :
    η (translatedAction w j (1 ⊗ₜ[ℚ] a) x) z = η x (P z) := by
  have h := hr (x * w.val) z
  rw [returned_apply, returned_apply, mul_assoc x w.val w.inv, w.val_inv, mul_one] at h
  exact h

variable {τ : J ≃+* J} (φ : V →ₛₗ[τ.toRingHom] V)

theorem translatedAction_commute (a : F) (P T : S → S) (σ : L ≃+* L)
    (hi : Function.Injective η) (hT : Function.Surjective T)
    (hr : ∀ x z, returned w η (x * j (1 ⊗ₜ[ℚ] a)) z = returned w η x (P z))
    (hc : ∀ z, P (T z) = T (P z)) (he : ∀ x z, η (φ x) (T z) = σ (η x z)) :
    ∀ x, φ (translatedAction w j (1 ⊗ₜ[ℚ] a) x) = translatedAction w j (1 ⊗ₜ[ℚ] a) (φ x) := by
  intro x
  apply hi
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := hT y
  rw [he, translatedAction_apply w j a P hr, translatedAction_apply w j a P hr, hc, he]

variable (s : J ≃ₐ[ℚ] J)
local notation "σ" => changeCoefficients (A := F) s.toAlgHom

theorem translatedAction_tensor (hs : ∀ a, τ a = s a)
    (hc : ∀ (a : F) x, φ (translatedAction w j (1 ⊗ₜ[ℚ] a) x) =
      translatedAction w j (1 ⊗ₜ[ℚ] a) (φ x)) (z : J ⊗[ℚ] F) (x : V) :
    φ (translatedAction w j z x) = translatedAction w j (σ z) (φ x) := by
  induction z using TensorProduct.inductionOn with
  | add y z hy hz =>
    unfold translatedAction at *
    simp only [map_add, mul_add, add_mul, hy, hz]
  | tmul b a =>
    have hb (b : J) : b ⊗ₜ[ℚ] a = b • ((1 : J) ⊗ₜ[ℚ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [changeCoefficients_tmul, hb b, hb (s.toAlgHom b)]
    unfold translatedAction at *
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, LinearMap.map_smulₛₗ, hc]
    rw [show τ.toRingHom b = s.toAlgHom b from hs b]

/-- Uniqueness of the operator relating perfect pairings forces the
comparison to be fixed in the coefficient field. -/
theorem comparison_fixed (hj : Function.Injective j) (hs : ∀ a, τ a = s a)
    (ho : Function.Surjective φ)
    (hc : ∀ (a : F) x, φ (translatedAction w j (1 ⊗ₜ[ℚ] a) x) =
      translatedAction w j (1 ⊗ₜ[ℚ] a) (φ x))
    (B H : LinearMap.BilinForm J V) [B.IsPerfPair] (m : J) (hm : m ≠ 0)
    (hB : ∀ x y, m * B (φ x) (φ y) = τ (B x y))
    (hH : ∀ x y, m * H (φ x) (φ y) = τ (H x y))
    (z : J ⊗[ℚ] F) (hz : ∀ x y, B x (translatedAction w j z y) = H x y) :
    σ z = z := by
  have h (y : V) : translatedAction w j (σ z) y = translatedAction w j z y := by
    apply (LinearMap.IsPerfPair.bijective_right B).1
    apply LinearMap.ext
    intro x
    obtain ⟨u, rfl⟩ := ho x
    obtain ⟨v, rfl⟩ := ho y
    apply mul_left_cancel₀ hm
    rw [LinearMap.flip_apply, LinearMap.flip_apply, ← translatedAction_tensor w j φ s hs hc,
      hB, hz, hz, hH]
  have he := h w.inv
  unfold translatedAction at he
  rw [w.inv_val, one_mul, one_mul] at he
  exact hj ((w⁻¹).isUnit.mul_right_cancel he)

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
