import Langlands.Covering.KazhdanPatterson.WellMatchedTransfer

/-! # Composition of well-matched transfers

For three groups with special pairs and isomorphisms `ι₁₂ : H₁ ≃* H₂`, `ι₂₃ : H₂ ≃* H₃` matching
the second subgroups and the Lagrangian characters, the transfer from `G₁` to `G₃` along
`ι₁₂.trans ι₂₃` is isomorphic to the transfer from `G₂` to `G₃` applied to the transfer from `G₁`
to `G₂` (Kaplan–Lapid–Zou, proof of Corollary 3.21: "immediate from (3.20)"). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup Representation

universe u₁ u₂ u₃ uV

variable {G₁ : Type u₁} [Group G₁] {G₂ : Type u₂} [Group G₂] {G₃ : Type u₃} [Group G₃]
  {A₁ H₁ N₁ : Subgroup G₁} {A₂ H₂ N₂ : Subgroup G₂} {A₃ H₃ N₃ : Subgroup G₃}
  (h₁ : IsSpecialPair A₁ H₁ N₁) (h₂ : IsSpecialPair A₂ H₂ N₂) (h₃ : IsSpecialPair A₃ H₃ N₃)
  {L₁ : Subgroup G₁} (hL₁ : L₁ ≤ N₁) (hLag₁ : IsLagrangian (L₁.subgroupOf N₁)) (θ₁ : L₁ →* ℂˣ)
  {L₂ : Subgroup G₂} (hL₂ : L₂ ≤ N₂) (hLag₂ : IsLagrangian (L₂.subgroupOf N₂)) (θ₂ : L₂ →* ℂˣ)
  {L₃ : Subgroup G₃} (hL₃ : L₃ ≤ N₃) (hLag₃ : IsLagrangian (L₃.subgroupOf N₃)) (θ₃ : L₃ →* ℂˣ)
  (ι₁₂ : H₁ ≃* H₂) (hι₁₂ : ∀ x : H₁, (x : G₁) ∈ N₁ ↔ ((ι₁₂ x : H₂) : G₂) ∈ N₂)
  (hθ₁₂ : ∀ (x : H₁) (hx₁ : (x : G₁) ∈ L₁) (hx₂ : ((ι₁₂ x : H₂) : G₂) ∈ L₂),
    θ₂ ⟨ι₁₂ x, hx₂⟩ = θ₁ ⟨x, hx₁⟩)
  (ι₂₃ : H₂ ≃* H₃) (hι₂₃ : ∀ x : H₂, (x : G₂) ∈ N₂ ↔ ((ι₂₃ x : H₃) : G₃) ∈ N₃)
  (hθ₂₃ : ∀ (x : H₂) (hx₂ : (x : G₂) ∈ L₂) (hx₃ : ((ι₂₃ x : H₃) : G₃) ∈ L₃),
    θ₃ ⟨ι₂₃ x, hx₃⟩ = θ₂ ⟨x, hx₂⟩)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include hι₁₂ hι₂₃ in
/-- The composite `ι₁₂.trans ι₂₃` matches `N₁` and `N₃`. -/
theorem trans_mem_iff (x : H₁) :
    (x : G₁) ∈ N₁ ↔ (((ι₁₂.trans ι₂₃) x : H₃) : G₃) ∈ N₃ :=
  (hι₁₂ x).trans (hι₂₃ (ι₁₂ x))

include h₂ hL₁ hLag₂ hι₁₂ hθ₁₂ hθ₂₃ in
/-- The composite `ι₁₂.trans ι₂₃` matches `θ₁` and `θ₃`: for `x ∈ L₁`, the element `ι₁₂ x` lies
in `H₂ ∩ N₂`, hence in `L₂`. -/
theorem trans_character_eq (x : H₁) (hx₁ : (x : G₁) ∈ L₁)
    (hx₃ : (((ι₁₂.trans ι₂₃) x : H₃) : G₃) ∈ L₃) :
    θ₃ ⟨(ι₁₂.trans ι₂₃) x, hx₃⟩ = θ₁ ⟨x, hx₁⟩ := by
  have hx₂ : ((ι₁₂ x : H₂) : G₂) ∈ L₂ :=
    h₂.inf_le_of_isLagrangian hLag₂ ⟨(ι₁₂ x).2, (hι₁₂ x).mp (hL₁ hx₁)⟩
  rw [← hθ₁₂ x hx₁ hx₂]
  exact hθ₂₃ (ι₁₂ x) hx₂ hx₃

variable (hAL₂ : A₂ ≤ L₂) (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL₂)))

/-- Transferring from `G₁` to `G₂` along `ι₁₂` and then from `G₂` to `G₃` along `ι₂₃` gives a
representation isomorphic to the transfer from `G₁` to `G₃` along `ι₁₂.trans ι₂₃`. Here `A₂ ≤ L₂`
and `θ₂` is injective on `A₂`. -/
def wellMatchedTransferCompEquiv (π : Representation ℂ G₁ V) :
    (wellMatchedTransfer h₂ h₃ hL₂ hLag₂ θ₂ hL₃ hLag₃ θ₃ ι₂₃ hι₂₃ hθ₂₃
        (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι₁₂ hι₁₂ hθ₁₂ π)).Equiv
      (wellMatchedTransfer h₁ h₃ hL₁ hLag₁ θ₁ hL₃ hLag₃ θ₃ (ι₁₂.trans ι₂₃)
        (trans_mem_iff ι₁₂ hι₁₂ ι₂₃ hι₂₃)
        (trans_character_eq h₂ hL₁ θ₁ hLag₂ θ₂ θ₃ ι₁₂ hι₁₂ hθ₁₂ ι₂₃ hθ₂₃) π) :=
  lagrangianInductionEquivOfEquiv h₃ hL₃ hLag₃ θ₃ _ _
    (equivCompOfEq (lagrangianRestrictionWellMatchedTransferEquiv h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂
        θ₂ ι₁₂ hι₁₂ hθ₁₂ hAL₂ hθ₂ π) ι₂₃.symm.toMonoidHom _ fun x => by
      simp [transferRestriction])

end Langlands.KazhdanPatterson
