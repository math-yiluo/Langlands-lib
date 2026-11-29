import Langlands.BushnellKutzko.RepresentationIntertwining

/-! # Intertwining computed inside an ambient subgroup -/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation

universe uG uW uW₁ uW₂

variable {G : Type uG} [Group G] {Γ : Subgroup G}

/-- A representation of a subgroup `K ≤ Γ` of `G`, viewed as a representation of the
corresponding subgroup of `Γ`. -/
abbrev toAmbient {K : Subgroup G} (hK : K ≤ Γ) {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K W) : Representation ℂ (K.subgroupOf Γ) W :=
  ρ.comp (Subgroup.subgroupOfEquivOfLe hK).toMonoidHom

variable {K₁ K₂ : Subgroup G} {W₁ : Type uW₁} {W₂ : Type uW₂}
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]

/-- An element of `Γ` intertwines two representations of subgroups of `Γ` inside `Γ` exactly
when it intertwines them inside `G`. -/
theorem intertwines_toAmbient_iff (hK₁ : K₁ ≤ Γ) (hK₂ : K₂ ≤ Γ)
    (ρ₁ : Representation ℂ K₁ W₁) (ρ₂ : Representation ℂ K₂ W₂) (x : Γ) :
    Intertwines (toAmbient hK₁ ρ₁) (toAmbient hK₂ ρ₂) x ↔ Intertwines ρ₁ ρ₂ (x : G) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨f.toLinearMap, fun h => ?_⟩, fun h0 => hf ?_⟩
    · let h' : intertwiningDomain (K₁.subgroupOf Γ) (K₂.subgroupOf Γ) x :=
        ⟨⟨h, hK₂ h.2.2⟩, h.2.1, h.2.2⟩
      exact f.isIntertwining' h'
    · apply IntertwiningMap.ext
      exact congrArg (fun m : intertwiningSpace ρ₁ ρ₂ (x : G) => m.toLinearMap) h0
  · rintro ⟨f, hf⟩
    refine ⟨⟨f.toLinearMap, fun h => ?_⟩, fun h0 => hf ?_⟩
    · let h' : intertwiningDomain K₁ K₂ (x : G) := ⟨h.1.1, h.2.1, h.2.2⟩
      exact f.isIntertwining' h'
    · apply IntertwiningMap.ext
      exact congrArg (fun m : intertwiningSpace (toAmbient hK₁ ρ₁) (toAmbient hK₂ ρ₂) x =>
        m.toLinearMap) h0

/-- The intertwining spaces computed inside `Γ` and inside `G` consist of the same linear
maps. -/
def intertwiningSpaceToAmbientEquiv (hK₁ : K₁ ≤ Γ) (hK₂ : K₂ ≤ Γ)
    (ρ₁ : Representation ℂ K₁ W₁) (ρ₂ : Representation ℂ K₂ W₂) (x : Γ) :
    intertwiningSpace (toAmbient hK₁ ρ₁) (toAmbient hK₂ ρ₂) x ≃ₗ[ℂ]
      intertwiningSpace ρ₁ ρ₂ (x : G) where
  toFun f := ⟨f.toLinearMap, fun h => f.isIntertwining' ⟨⟨h, hK₂ h.2.2⟩, h.2.1, h.2.2⟩⟩
  invFun f := ⟨f.toLinearMap, fun h => f.isIntertwining' ⟨h.1.1, h.2.1, h.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Langlands.BushnellKutzko
