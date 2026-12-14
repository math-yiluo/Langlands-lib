import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonSpace
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Transport of a regular comparison to prescribed period descent -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {J L A S : Type} [Field J] [Field L] [Ring A] [Algebra ℚ A]
    [Algebra ℚ J] [Algebra ℚ L] [Algebra J L] [IsScalarTower ℚ J L]
    [AddCommGroup S] [Module L S] {r : ℕ}
local notation "V" => J ⊗[ℚ] A
local notation "W" => L ⊗[ℚ] A

/-- Coefficient change after right translation by a unit of the smaller algebra. -/
def translated (w : (J ⊗[ℚ] A)ˣ) : V →ₗ[J] W :=
  (Algebra.TensorProduct.map (Algebra.ofId J L) (AlgHom.id ℚ A)).toLinearMap.comp
    (w.mulRightLinearEquiv J).toLinearMap

theorem translated_bijective (w : (J ⊗[ℚ] A)ˣ) :
    Function.Bijective ((translated (L := L) w).liftBaseChange L) := by
  let e := (LinearEquiv.baseChange J L V V (w.mulRightLinearEquiv J)).trans (cancelBaseChange ℚ J L L A)
  have he : (translated (L := L) w).liftBaseChange L = e.toLinearMap := by
    apply (TensorProduct.isBaseChange J V L).algHom_ext
    intro x
    change (translated w).liftBaseChange L ((1 : L) ⊗ₜ[J] x) = e ((1 : L) ⊗ₜ[J] x)
    rw [LinearMap.liftBaseChange_one_tmul]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
    change translated w x = cancelBaseChange ℚ J L L A ((1 : L) ⊗ₜ[J] (x * w.val))
    change Algebra.TensorProduct.map (Algebra.ofId J L) (AlgHom.id ℚ A) (x * w.val) = _
    generalize x * w.val = y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, TensorProduct.tmul_add, map_add]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, cancelBaseChange_tmul, Algebra.smul_def, mul_one]
      rfl
  rw [he]
  exact e.bijective

variable (D : Comparison J L (J ⊗[ℚ] A) S A r)

/-- Transport the two-sided comparison using the conjugator of the norm,
keeping the full scalar extension invertible. -/
theorem Comparison.initial (w : (J ⊗[ℚ] A)ˣ) (g : A)
    (hl : ∀ a x, D.left a x = (1 ⊗ₜ[ℚ] a) * x)
    (hp : ∀ x, D.Φ^[r] x * w.val * (1 ⊗ₜ[ℚ] g) = x * w.val)
    (e : W ≃ₗ[L] Module.Dual L S)
    (ha : ∀ a x z, e ((1 ⊗ₜ[ℚ] a) * x) z = e x (D.right a z))
    (hg : ∀ x z, e (x * (1 ⊗ₜ[ℚ] g)) z = e x (D.π z)) :
    ∃ η : D.space, Function.Bijective (D.extend η) := by
  let u := translated (L := L) w
  let f := (e.toLinearMap.restrictScalars J).comp u
  let c : V →ₐ[J] W := Algebra.TensorProduct.map (Algebra.ofId J L) (AlgHom.id ℚ A)
  have hc (a : A) : c (1 ⊗ₜ[ℚ] a) = 1 ⊗ₜ[ℚ] a := by
    unfold c
    rw [Algebra.TensorProduct.map_tmul, map_one]; rfl
  have hf : f ∈ D.space := by
    constructor
    · intro a x z
      change e (c (D.left a x * w.val)) z = e (c (x * w.val)) (D.right a z)
      rw [hl, mul_assoc, map_mul, hc, ha]
    · intro x z
      change e (c (D.Φ^[r] x * w.val)) (D.π z) = e (c (x * w.val)) z
      rw [← hg, ← hc, ← map_mul, hp]
  refine ⟨⟨f, hf⟩, ?_⟩
  have he : f.liftBaseChange L = e.toLinearMap.comp (u.liftBaseChange L) := by
    apply (TensorProduct.isBaseChange J V L).algHom_ext
    intro x
    change f.liftBaseChange L ((1 : L) ⊗ₜ[J] x) = e (u.liftBaseChange L ((1 : L) ⊗ₜ[J] x))
    rw [LinearMap.liftBaseChange_one_tmul, LinearMap.liftBaseChange_one_tmul]
    rfl
  change Function.Bijective (f.liftBaseChange L)
  rw [he]
  exact e.bijective.comp (translated_bijective w)

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
