import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittFixed
import Langlands.Shimura.Unitary.Involution
import Mathlib.RingTheory.Flat.Basic

/-! # Descent of fixed comparison units in the cyclic coefficient extension -/

noncomputable section

open Langlands.BaseChange
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
open AlgebraInvolution (changeCoefficients changeCoefficients_tmul)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K J A : Type} [Field K] [Field J] [Algebra ℚ K] [Algebra ℚ J]
    [Algebra K J] [IsScalarTower ℚ K J] [Ring A] [Algebra ℚ A] {r : ℕ}

/-- Extension in the first factor of the rational tensor product. -/
def enlarge (J : Type) [Field J] [Algebra ℚ J] [Algebra K J] [IsScalarTower ℚ K J] :
    K ⊗[ℚ] A →ₐ[ℚ] J ⊗[ℚ] A := changeCoefficients (IsScalarTower.toAlgHom ℚ K J)

theorem enlarge_injective : Function.Injective (enlarge (K := K) (A := A) J) := by
  let i := IsScalarTower.toAlgHom ℚ K J
  have he : (enlarge (K := K) (A := A) J).toLinearMap = i.toLinearMap.rTensor A := by
    apply TensorProduct.ext'
    intro x a
    rfl
  exact show Function.Injective (enlarge (K := K) (A := A) J).toLinearMap from by
    rw [he]
    exact Module.Flat.rTensor_preserves_injective_linearMap _ i.injective

theorem enlarge_comm (c : A →ₐ[ℚ] A) (x : K ⊗[ℚ] A) :
    enlarge J (Algebra.TensorProduct.map (AlgHom.id K K) c x) =
      Algebra.TensorProduct.map (AlgHom.id J J) c (enlarge J x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a b => rfl

variable {τ : J ≃ₐ[K] J} (hτ : IsCyclicAlgebra τ r)
local notation "σ" => changeCoefficients (A := A) (τ.restrictScalars ℚ).toAlgHom

include hτ in
theorem exists_enlarge (x : J ⊗[ℚ] A) (hx : σ x = x) :
    ∃ z : K ⊗[ℚ] A, enlarge J z = x := by
  let i := IsScalarTower.toAlgHom ℚ K J
  let d : J →ₗ[ℚ] J := (τ.restrictScalars ℚ).toLinearMap - LinearMap.id
  have hex : Function.Exact i.toLinearMap d := by
    intro y
    change τ y - y = 0 ↔ ∃ z, algebraMap K J z = y
    rw [sub_eq_zero]
    exact ⟨hτ.2.2.2.2 y, fun ⟨z, hz⟩ => by rw [← hz, τ.commutes]⟩
  have hd : d.rTensor A = (σ).toLinearMap - LinearMap.id := by
    apply TensorProduct.ext'
    intro b a
    rw [LinearMap.rTensor_tmul, LinearMap.sub_apply, LinearMap.id_apply]
    change (τ b - b) ⊗ₜ[ℚ] a = _
    rw [TensorProduct.sub_tmul]
    rfl
  have hz : d.rTensor A x = 0 := by rw [hd]; exact sub_eq_zero.mpr hx
  obtain ⟨z, hz⟩ := (Module.Flat.rTensor_exact A hex x).mp hz
  exact ⟨z, hz⟩

include hτ in
/-- A fixed unit with the required adjoint symmetry descends with its inverse. -/
theorem exists_enlarge_unit (c : A →ₐ[ℚ] A) (x : (J ⊗[ℚ] A)ˣ) (hx : σ x.val = x.val)
    (hc : Algebra.TensorProduct.map (AlgHom.id J J) c x.val = x.val) :
    ∃ z : (K ⊗[ℚ] A)ˣ, enlarge J z.val = x.val ∧
      Algebra.TensorProduct.map (AlgHom.id K K) c z.val = z.val := by
  have hi : σ x.inv = x.inv := by
    apply x.isUnit.mul_left_cancel
    calc
      _ = σ x.val * σ x.inv := by rw [hx]
      _ = _ := by rw [← map_mul, x.val_inv, map_one]
  obtain ⟨z, hz⟩ := exists_enlarge hτ x.val hx
  obtain ⟨w, hw⟩ := exists_enlarge hτ x.inv hi
  have hinj := enlarge_injective (K := K) (A := A) (J := J)
  have hz₁ : z * w = 1 := hinj (by rw [map_mul, hz, hw, x.val_inv, map_one])
  have hz₂ : w * z = 1 := hinj (by rw [map_mul, hz, hw, x.inv_val, map_one])
  refine ⟨⟨z, w, hz₁, hz₂⟩, hz, hinj ?_⟩
  change enlarge J (Algebra.TensorProduct.map (AlgHom.id K K) c z) = enlarge J z
  rw [enlarge_comm, hz, hc]

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
