import Langlands.Stabilization.Spectral.CasimirRadius
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Cartan restriction and Gram matrices of invariant forms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Langlands.Algebra.HarishChandra LieModule Matrix
open scoped ComplexOrder

namespace Langlands.Stabilization.Spectral.CartanCasimir

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} {n : ℕ} (b : Module.Basis (Fin n) ℂ H)

/-- Every nonzero weight space is orthogonal to the Cartan. -/
theorem nondegenerate_restrict (B : LinearMap.BilinForm ℂ L) (hB : B.Nondegenerate)
    (hI : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hH : IsSplitCartan H) :
    (B.restrict H.toSubmodule).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  apply Subtype.ext
  apply hB.1
  intro y
  obtain ⟨C⟩ := hH.nonempty_weightBasis
  have hx0 : (x : L) ∈ weightSpace L (0 : H → ℂ) := by
    change (x : L) ∈ (weightSpace L (0 : H → ℂ) : Submodule ℂ L)
    rw [hH.weightSpace_zero]
    exact x.property
  rw [← C.b.sum_repr y, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, smul_eq_mul]
  suffices B x.val (C.b i) = 0 by rw [this, mul_zero]
  by_cases hw : ⇑(C.w i) = 0
  · have hi := C.mem i
    rw [hw] at hi
    have hi' : C.b i ∈ H.toSubmodule := by rw [← hH.weightSpace_zero]; exact hi
    exact hx ⟨_, hi'⟩
  · obtain ⟨h, hh⟩ := Function.ne_iff.mp hw
    have hz : ⁅(h : L), x.val⁆ = 0 := by
      change ⁅h, x.val⁆ = 0
      rw [mem_weightSpace] at hx0
      rw [hx0 h, Pi.zero_apply, zero_smul]
    have he : ⁅(h : L), C.b i⁆ = C.w i h • C.b i := by
      have hi := C.mem i
      rw [mem_weightSpace] at hi
      exact hi h
    apply (mul_eq_zero.mp (show C.w i h * B x.val (C.b i) = 0 from ?_)).resolve_left hh
    rw [← smul_eq_mul, ← map_smul, ← he, ← hI, ← lie_skew, hz, neg_zero, map_zero]
    rfl

/-- Restriction of an invariant form to a split Cartan supplies all
the bilinear data for the Casimir evaluation. -/
def ofInvariant (B : LinearMap.BilinForm ℂ L) (hB : B.Nondegenerate) (hS : B.IsSymm)
    (hI : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hH : IsSplitCartan H) :
    CartanCasimir H :=
  ⟨B, hB, hS, hI, nondegenerate_restrict B hB hI hH⟩

variable (B : CartanCasimir H)

local notation "BH" => B.form.restrict H.toSubmodule

/-- The Cartan Gram matrix of the original form, before inversion. -/
def gram : Matrix (Fin n) (Fin n) ℂ := LinearMap.BilinForm.toMatrix b BH

theorem nonnegative_of_gram (hg : (B.gram b).PosSemidef) : B.Nonnegative b := by
  intro f hf
  let x := ((BH).toDual B.cartan).symm f
  let z := fun i => b.repr x i
  have hz (i : Fin n) : (B.gram b *ᵥ z) i = f (b i) := by
    have he : (BH) x (b i) = f (b i) := LinearMap.BilinForm.apply_toDual_symm_apply f _
    rw [← he]
    have he' : (BH) x (b i) = (BH) (b i) x := B.symmetric.eq _ _
    rw [he']
    conv_rhs => rw [← b.sum_repr x, map_sum]
    simp only [gram, mulVec, dotProduct, LinearMap.BilinForm.toMatrix_apply, z, map_smul,
      smul_eq_mul, mul_comm]
  have hs (i : Fin n) : star (f (b i)) = f (b i) := by
    apply Complex.ext <;> simp [hf]
  have he : star z ⬝ᵥ (B.gram b *ᵥ z) = star (f x) := by
    conv_rhs => rw [← b.sum_repr x, map_sum]
    simp only [dotProduct, Pi.star_apply, hz, star_sum, map_smul, smul_eq_mul,
      star_mul, hs, z, mul_comm]
  have hp := hg.dotProduct_mulVec_nonneg z
  rw [he, star_nonneg_iff] at hp
  exact ⟨(Complex.nonneg_iff.mp hp).1, (Complex.nonneg_iff.mp hp).2.symm⟩

end Langlands.Stabilization.Spectral.CartanCasimir
