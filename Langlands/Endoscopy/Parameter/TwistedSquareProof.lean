import Langlands.Endoscopy.Parameter.TwistedSquareStatement
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Proof of the twisted square statement -/

noncomputable section
namespace Langlands.Endoscopy.Parameter

open Matrix Module

universe u

namespace TwistedSquare

variable {Γ : Type u} [Group Γ] {N : ℕ}

theorem eq_of_pair {B : LinearMap.BilinForm ℂ (Fin N → ℂ)} (hB : B.Nondegenerate)
    {u v : Fin N → ℂ} (h : ∀ y, B u y = B v y) : u = v :=
  sub_eq_zero.mp (hB.1 (u - v) fun y => by simp [h y])

theorem mulVec_mul (ρ : Γ →* GL (Fin N) ℂ) (a b : Γ) (x : Fin N → ℂ) :
    (ρ a).val *ᵥ ((ρ b).val *ᵥ x) = (ρ (a * b)).val *ᵥ x := by
  rw [Matrix.mulVec_mulVec, map_mul, Units.val_mul]

theorem d_mul_c (D : ConjugationData Γ) (g : Γ) : D.d * D.c g = D.c.symm g * D.d := by
  have h := D.twice (D.c.symm g)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]
  group

end TwistedSquare

open TwistedSquare in
theorem twistedSquare : TwistedSquareStatement.{u} := by
  intro Γ _ D N ρ B hB
  have hinv := hB.2
  refine ⟨?_, ?_⟩
  · let C : LinearMap.BilinForm ℂ (Fin N → ℂ) := B.flip.compLeft (Matrix.toLin' (ρ D.d).val)
    have hC : ∀ x y, C x y = B y ((ρ D.d).val *ᵥ x) := fun x y => by
      simp [C, LinearMap.BilinForm.compLeft_apply, Matrix.toLin'_apply]
    refine ⟨C.symmCompOfNondegenerate B hB.1, fun x y => ?_, fun S' hS' => ?_⟩
    · rw [LinearMap.BilinForm.symmCompOfNondegenerate_left_apply, hC]
    · refine LinearMap.ext fun x => eq_of_pair hB.1 fun y => ?_
      rw [hS', LinearMap.BilinForm.symmCompOfNondegenerate_left_apply, hC]
  intro S hS
  have hcomm0 : ∀ g x, S ((ρ (D.c g)).val *ᵥ x) = (ρ (D.c g)).val *ᵥ S x := by
    intro g x
    refine eq_of_pair hB.1 fun z => ?_
    obtain ⟨y, rfl⟩ : ∃ y, z = (ρ g).val *ᵥ y :=
      ⟨(↑(ρ g)⁻¹ : Matrix (Fin N) (Fin N) ℂ) *ᵥ z, by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]⟩
    rw [hS, hinv, mulVec_mul, d_mul_c, ← mulVec_mul, hS]
    have h := hinv (D.c.symm g) y ((ρ D.d).val *ᵥ x)
    rwa [MulEquiv.apply_symm_apply] at h
  have hcomm : ∀ g x, S ((ρ g).val *ᵥ x) = (ρ g).val *ᵥ S x := by
    intro g x
    have h := hcomm0 (D.c.symm g) x
    rwa [MulEquiv.apply_symm_apply] at h
  have hiso : ∀ x y, B (S x) (S y) = B x y := by
    intro x y
    have h := hinv D.d x y
    rw [D.fixed] at h
    rw [hS, hS, h]
  have horth : ∀ a b : ℂ, a * b ≠ 1 →
      ∀ x ∈ Module.End.eigenspace S a, ∀ y ∈ Module.End.eigenspace S b, B x y = 0 := by
    intro a b hab x hx y hy
    rw [Module.End.mem_eigenspace_iff] at hx hy
    have h := hiso x y
    rw [hx, hy] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have h' : (1 - a * b) * B x y = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact absurd (by linear_combination -h1 : a * b = 1) hab
    · exact h1
  refine ⟨hcomm, hiso, horth, ?_, ?_, ?_⟩
  · intro ε x hx y
    rw [Module.End.mem_eigenspace_iff] at hx
    rw [← hS, hx, LinearMap.map_smul₂, smul_eq_mul]
  · intro ε hε
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    constructor
    · intro hpar
      refine LinearMap.ext fun x => eq_of_pair hB.1 fun y => ?_
      rw [hS, LinearMap.smul_apply, Module.End.one_apply, LinearMap.map_smul₂, smul_eq_mul,
        hpar x y, ← mul_assoc, hεε, one_mul]
    · intro hSε x y
      have h := hS x y
      rw [hSε, LinearMap.smul_apply, Module.End.one_apply, LinearMap.map_smul₂,
        smul_eq_mul] at h
      rw [← h, ← mul_assoc, hεε, one_mul]
  · intro hss a x hx hperp
    refine hB.1.1 x fun y => ?_
    have hy : y ∈ ⨆ b : ℂ, Module.End.eigenspace S b := by
      rw [hss.iSup_eigenspace_eq_top]; trivial
    refine Submodule.iSup_induction (fun b : ℂ => Module.End.eigenspace S b) (motive := fun y => B x y = 0)
      hy ?_ ?_ ?_
    · intro b z hz
      by_cases hab : a * b = 1
      · rw [eq_inv_of_mul_eq_one_right hab] at hz
        exact hperp z hz
      · exact horth a b hab x hx z hz
    · simp
    · intro y₁ y₂ h₁ h₂
      simp [h₁, h₂]

end Langlands.Endoscopy.Parameter
