import Langlands.Ngo.Nonstandard.PairedCharacteristic
import Langlands.Ngo.Nonstandard.DenominatorProof
import Langlands.Ngo.Nonstandard.WeylComparisonProof
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Character kernels, monodromy orders and Weyl orders of a nonstandard pair -/

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

private theorem mem_character_ker_iff {Γ : Type*} [Group Γ] (D : BasedDatum)
    (r : Γ →* D.datum.Aut) (g : Γ) :
    g ∈ ((RootPairing.Equiv.weightHom D.datum).comp r).ker ↔
      ∀ x : D.XQ, (r g).weightEquiv.baseChange ℤ ℚ _ _ x = x := by
  change (r g).weightEquiv = 1 ↔ _
  constructor
  · intro h x
    rw [h, LinearEquiv.baseChange_one]
    rfl
  · intro h
    apply LinearEquiv.ext
    intro x
    apply characterRatMap_injective D
    exact h (ratMap D.X x)

/-- Compatible finite actions have equal character kernels and hence equal image orders.
The rational isogeny also identifies the orders of the Weyl groups. -/
theorem pairedOrder {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) : PairedOrderStatement ρ := by
  let rA := (RootPairing.Equiv.weightHom A.datum).comp ρ.first
  let rB := (RootPairing.Equiv.weightHom B.datum).comp ρ.second
  have hker : rA.ker = rB.ker := by
    ext g
    rw [mem_character_ker_iff, mem_character_ker_iff]
    have comm := (ρ.compat g).2.2.1
    constructor
    · intro ha x
      apply ψ.pull.injective
      rw [← comm, ha]
    · intro hb y
      obtain ⟨x, rfl⟩ := ψ.pull.surjective y
      rw [comm, hb]
  refine ⟨hker, ?_, ?_⟩
  · change Nat.card rA.range = Nat.card rB.range
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange rA).toEquiv,
        ← Nat.card_congr (QuotientGroup.quotientKerEquivRange rB).toEquiv, hker]
  · obtain ⟨e, _, _⟩ := weylComparison ψ
    exact Nat.card_congr e.toEquiv

end Langlands.Ngo.Nonstandard
