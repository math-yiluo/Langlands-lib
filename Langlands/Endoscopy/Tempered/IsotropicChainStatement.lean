import Langlands.Endoscopy.Classical.IsotropicFlagReduction

/-! # Simultaneous reduction of isotropic subspaces -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix

universe u v w

/-- A line reduction acting in the successive orthogonal complements
straightens an arbitrary chain of totally isotropic subspaces when the
middle part of the form is anisotropic. -/
def IsotropicChainStatement : Prop :=
  ∀ {G : Type u} [Group G] {F : Type v} [Field F] {N r : ℕ} {τ : _root_.RingInvo F}
    {ε : ℤˣ} (C : IsotropicFlagCoordinates G F N r τ ε) (K : Subgroup G),
    C.ReducesLines K →
    (∀ z : Fin N → F, C.B z z = 0 → (∀ j : Fin N, j.val < r → z j = 0 ∧ z j.rev = 0) →
      z = 0) →
    ∀ {ι : Type w} (S : ι → Submodule F (Fin N → F)),
      (∀ i j, S i ≤ S j ∨ S j ≤ S i) →
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, C.B x y = 0) →
      ∃ k : K, ∀ i, ∃ m ≤ r, ∀ x : Fin N → F,
        x ∈ S i ↔ ∀ j : Fin N, m ≤ j.val → ((C.ρ k.val).val *ᵥ x) j = 0

end Langlands.Endoscopy.Tempered
