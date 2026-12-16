import Langlands.Ngo.Nonstandard.CharacterLattices
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Flat.Basic

/-! # Integral multiples of the rational character maps -/

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

/-- Rationalization embeds the free character lattice. -/
theorem characterRatMap_injective (D : BasedDatum) : Function.Injective (ratMap D.X) :=
  Module.Flat.tensorProduct_mk_injective ℤ D.X ℚ

private theorem liftMultiple {A B : BasedDatum} (e : B.XQ ≃ₗ[ℚ] A.XQ) (n : ℕ)
    (h : ∀ x, ∃ y, ratMap A.X y = n • e (ratMap B.X x)) :
    ∃ f : B.X →ₗ[ℤ] A.X, ∀ x, ratMap A.X (f x) = n • e (ratMap B.X x) := by
  choose f hf using h
  have hadd (x y : B.X) : f (x + y) = f x + f y := by
    apply characterRatMap_injective A
    rw [hf, map_add, map_add, smul_add, map_add, hf, hf]
  exact ⟨(AddMonoidHom.mk' f hadd).toIntLinearMap, hf⟩

/-- The product of the lattice indices clears both character maps simultaneously. -/
theorem clearedCharacterMaps {A B : BasedDatum} (ψ : Isogeny A B) :
    ∃ (f : B.X →ₗ[ℤ] A.X) (g : A.X →ₗ[ℤ] B.X),
      (∀ x, ratMap A.X (f x) = (firstIndex ψ * secondIndex ψ) • ψ.pull (ratMap B.X x)) ∧
      (∀ y, ratMap B.X (g y) = (firstIndex ψ * secondIndex ψ) • ψ.pull.symm (ratMap A.X y)) := by
  let n := firstIndex ψ * secondIndex ψ
  have forward (x : B.X) : ∃ y, ratMap A.X y = n • ψ.pull (ratMap B.X x) := by
    have hx : ψ.pull (ratMap B.X x) ∈ secondLattice ψ := ⟨x, rfl⟩
    change n • ψ.pull (ratMap B.X x) ∈ firstLattice A
    unfold n
    rw [mul_smul]
    exact (firstLattice A).nsmul_mem ((firstLattice A).nsmul_relIndex_mem hx) _
  have backward (y : A.X) : ∃ x, ratMap B.X x = n • ψ.pull.symm (ratMap A.X y) := by
    have hy : ratMap A.X y ∈ firstLattice A := ⟨y, rfl⟩
    have hmem : n • ratMap A.X y ∈ secondLattice ψ := by
      unfold n
      rw [Nat.mul_comm, mul_smul]
      exact (secondLattice ψ).nsmul_mem ((secondLattice ψ).nsmul_relIndex_mem hy) _
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, ψ.pull.injective ?_⟩
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    exact hx
  obtain ⟨f, hf⟩ := liftMultiple ψ.pull n forward
  obtain ⟨g, hg⟩ := liftMultiple ψ.pull.symm n backward
  exact ⟨f, g, hf, hg⟩

/-- At a good prime the common denominator is prime to the residue characteristic. -/
theorem denominator {A B : BasedDatum} (ψ : Isogeny A B) (p : ℕ) : DenominatorStatement ψ p := by
  rintro ⟨hp, h₁, h₂⟩
  obtain ⟨f, g, hf, hg⟩ := clearedCharacterMaps ψ
  exact ⟨firstIndex ψ * secondIndex ψ, f, g, fun h => (hp.dvd_mul.mp h).elim h₁ h₂, hf, hg⟩

end Langlands.Ngo.Nonstandard
