import Langlands.Endoscopy.SimultaneousTransfer.Elliptic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v

/-- Numerical data for MW I.4.9 (4) and (5). The last field asks for a
translation of the row indices separating each two distinct columns. -/
structure FiniteBlock (I : Type u) (J : Type v) [Fintype I] [Fintype J] where
  index : I → ℕ
  pos : ∀ i, 0 < index i
  root : J → ℂ
  root_ne : ∀ j, root j ≠ 0
  delta : J → I → ℂ
  nonzero : ∀ j i, delta j i ≠ 0
  size : Fintype.card I = Fintype.card J
  separate : ∀ i k, i ≠ k → ∃ (σ : Equiv.Perm J) (a : ℂ), a ≠ 1 ∧
    ∀ j, (delta (σ j) i)⁻¹ * delta (σ j) k = a * ((delta j i)⁻¹ * delta j k)

namespace FiniteBlock
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J] (B : FiniteBlock I J)

def coeff (j : J) (i : I) : ℂ := B.root j * B.delta j i * (B.index i : ℂ)⁻¹

def inverseCoeff (i : I) (j : J) : ℂ :=
  (B.index i : ℂ) * (Fintype.card I : ℂ)⁻¹ * (B.root j)⁻¹ * (B.delta j i)⁻¹

def forward : (I → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun x j := ∑ i, B.coeff j i * x i
  map_add' x y := by ext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def backward (y : J → ℂ) (i : I) : ℂ := ∑ j, B.inverseCoeff i j * y j

theorem cancel (i k : I) (h : i ≠ k) : ∑ j, (B.delta j i)⁻¹ * B.delta j k = 0 := by
  obtain ⟨σ, a, ha, he⟩ := B.separate i k h
  have e := Equiv.sum_comp σ (fun j => (B.delta j i)⁻¹ * B.delta j k)
  simp only [he, ← Finset.mul_sum] at e
  exact (mul_eq_zero.mp (show (a - 1) * (∑ j, (B.delta j i)⁻¹ * B.delta j k) = 0 by
    rw [sub_mul, e, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr ha)

theorem orthogonal (i k : I) [Decidable (i = k)] :
    ∑ j, B.inverseCoeff i j * B.coeff j k = if i = k then 1 else 0 := by
  have eq : ∀ j, B.inverseCoeff i j * B.coeff j k =
      ((B.index i : ℂ) * (Fintype.card I : ℂ)⁻¹ * (B.index k : ℂ)⁻¹) *
        ((B.delta j i)⁻¹ * B.delta j k) := by
    intro j
    unfold inverseCoeff coeff
    calc
      _ = ((B.index i : ℂ) * (Fintype.card I : ℂ)⁻¹ * (B.index k : ℂ)⁻¹) *
          ((B.delta j i)⁻¹ * B.delta j k) * ((B.root j)⁻¹ * B.root j) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (B.root_ne j), mul_one]
  simp only [eq, ← Finset.mul_sum]
  split
  · next e =>
    subst k
    have hn : (B.index i : ℂ) ≠ 0 := by exact_mod_cast (B.pos i).ne'
    have hc : (Fintype.card I : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    simp only [inv_mul_cancel₀ (B.nonzero _ _), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← B.size]
    field_simp
  · next e => rw [B.cancel i k e, mul_zero]

theorem left : Function.LeftInverse B.backward B.forward := by
  classical
  intro x
  funext i
  change ∑ j, B.inverseCoeff i j * (∑ k, B.coeff j k * x k) = x i
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, B.orthogonal]
  simp

/-- The two displayed transforms give a linear equivalence. -/
def equiv : (I → ℂ) ≃ₗ[ℂ] (J → ℂ) where
  toLinearMap := B.forward
  invFun := B.backward
  left_inv := B.left
  right_inv := by
    have dim : Module.finrank ℂ (I → ℂ) = Module.finrank ℂ (J → ℂ) := by
      simp only [Module.finrank_pi, B.size]
    have onto : Function.Surjective B.forward :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp B.left.injective
    intro y
    obtain ⟨x, rfl⟩ := onto y
    exact congrArg B.forward (B.left x)

end FiniteBlock
end Langlands.Endoscopy.SimultaneousTransfer
