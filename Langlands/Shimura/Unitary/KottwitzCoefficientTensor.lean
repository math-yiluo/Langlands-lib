import Langlands.Shimura.Unitary.KottwitzRelativeScalars

/-! # The two scalar extensions in a relative coefficient algebra -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped TensorProduct

namespace Langlands.Shimura.KottwitzLocal.CoefficientTensor
open Langlands.BaseChange

variable {k F M L : Type*} [Field k] [Field F] [CommRing M] [CommRing L]
    [Algebra k F] [Algebra F M] [Algebra k M] [IsScalarTower k F M] [Algebra k L]

/-- The extension of the scalar inclusion on the left. -/
def scalar (k F M L : Type*) [Field k] [Field F] [CommRing M] [CommRing L]
    [Algebra k F] [Algebra F M] [Algebra k M] [IsScalarTower k F M] [Algebra k L] :
    F ⊗[k] L →ₐ[k] M ⊗[k] L :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom k F M) (AlgHom.id k L)

theorem scalar_tmul (a : F) (s : L) :
    scalar k F M L (a ⊗ₜ[k] s) = (algebraMap F M a) ⊗ₜ[k] s := rfl

theorem scalar_injective [Nontrivial M] : Function.Injective (scalar k F M L) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap
    (M := L) (IsScalarTower.toAlgHom k F M).toLinearMap (algebraMap F M).injective
  exact h

/-- Reassociate the extended scalars with the original coefficient algebra. -/
def tensor (k F M L : Type*) [Field k] [Field F] [CommRing M] [CommRing L]
    [Algebra k F] [Algebra F M] [Algebra k M] [IsScalarTower k F M] [Algebra k L] :
    ((F ⊗[k] L) ⊗[F] M) ≃+* (M ⊗[k] L) :=
  (Algebra.TensorProduct.comm F (F ⊗[k] L) M).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange k F F M L).toRingEquiv

theorem tensor_tmul (s : F ⊗[k] L) (m : M) :
    tensor k F M L (s ⊗ₜ[F] m) = scalar k F M L s * (m ⊗ₜ[k] (1 : L)) := by
  induction s with
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, hs, ht, map_add, add_mul]
  | tmul a b =>
    change Algebra.TensorProduct.cancelBaseChange k F F M L (m ⊗ₜ[F] (a ⊗ₜ[k] b)) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, scalar_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The coefficient involution fixes the common extension on the right. -/
def involution (k L : Type*) [Field k] [CommRing L] [Algebra k F] [Algebra k M]
    [IsScalarTower k F M] [Algebra k L] (σ : M ≃ₐ[F] M) : (M ⊗[k] L) ≃ₐ[k] (M ⊗[k] L) :=
  Algebra.TensorProduct.congr (σ.restrictScalars k) (AlgEquiv.refl : L ≃ₐ[k] L)

theorem involution_tmul (σ : M ≃ₐ[F] M) (m : M) (s : L) :
    involution k L σ (m ⊗ₜ[k] s) = σ m ⊗ₜ[k] s := rfl

theorem involutive (σ : M ≃ₐ[F] M) (hσ : ∀ m, σ (σ m) = m) (x : M ⊗[k] L) :
    involution k L σ (involution k L σ x) = x := by
  induction x with
  | tmul m s => rw [involution_tmul, involution_tmul, hσ]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem fixed_iff [CharZero k] (σ : M ≃ₐ[F] M) (hσ : IsCyclicAlgebra σ 2) (x : M ⊗[k] L) :
    involution k L σ x = x ↔ x ∈ Set.range (scalar k F M L) := by
  constructor
  · intro hx
    have tr (z : M ⊗[k] L) : ∃ t, scalar k F M L t = z + involution k L σ z := by
      induction z with
      | add a b ha hb =>
        obtain ⟨r, hr⟩ := ha
        obtain ⟨s, hs⟩ := hb
        exact ⟨r+s, by rw [map_add, hr, hs, map_add]; abel⟩
      | tmul m s =>
        obtain ⟨a,ha⟩ := hσ.2.2.2.2 (m + σ m) (by
          have hh : σ (σ m) = m := DFunLike.congr_fun (show σ * σ = 1 by rw [← sq, hσ.pow_eq_one]) m
          rw [map_add, hh, add_comm])
        exact ⟨a ⊗ₜ[k] s, by rw [scalar_tmul, ha, TensorProduct.add_tmul, involution_tmul]⟩
    obtain ⟨t,ht⟩ := tr x
    refine ⟨(2 : k)⁻¹ • t, ?_⟩
    rw [map_smul, ht, hx, ← two_smul k, inv_smul_smul₀ two_ne_zero]
  · rintro ⟨t,rfl⟩
    induction t with
    | tmul a s => rw [scalar_tmul, involution_tmul, AlgEquiv.commutes]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

end Langlands.Shimura.KottwitzLocal.CoefficientTensor
