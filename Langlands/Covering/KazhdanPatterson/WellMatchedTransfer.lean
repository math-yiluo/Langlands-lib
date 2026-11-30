import Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence

/-! # Transfer between well-matched special pairs

Kaplan–Lapid–Zou, Proposition 3.19, on objects. Let `(H₁, N₁)` and `(H₂, N₂)` be special pairs
in groups `G₁` and `G₂`, with kernels `A₁`, `A₂`, and let `ι : H₁ ≃* H₂` be an isomorphism
carrying `H₁ ∩ N₁` onto `H₂ ∩ N₂`. Let `L₁`, `L₂` be Lagrangian subgroups of `N₁`, `N₂` and
`θ₁`, `θ₂` characters of them whose restrictions to `H₁ ∩ N₁` and `H₂ ∩ N₂` correspond under
`ι`. The transfer of a representation `π` of `G₁` is `LI_{θ₂} (LR_{θ₁} π ∘ ι⁻¹)` (3.20).

If `A₂ ≤ L₂` and `θ₂` is injective on `A₂`, then `LR_{θ₂} (T π) ≅ LR_{θ₁} π ∘ ι⁻¹`. If moreover
`A₂` is central, finite and cyclic, the transfer is locally-`χ₂` on `Z_{N₂}(G₂)` for the
restriction `χ₂` of `θ₂`, and it is characterized up to isomorphism by the first property among
such representations. When both `(A_i, L_i, θ_i)` satisfy these conditions, the transfer back
along `ι⁻¹` is inverse to it up to isomorphism on representations that are locally-`χ_i` on
`Z_{N_i}(G_i)`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup Representation

universe u₁ u₂ uV uW

section Base

variable {G₁ : Type u₁} [Group G₁] {G₂ : Type u₂} [Group G₂] {Gbar : Type*} [Group Gbar]
  {H₁ N₁ : Subgroup G₁} {H₂ N₂ : Subgroup G₂}

/-- Over a common base group: if `p₁ : G₁ → Gbar` and `p₂ : G₂ → Gbar` have kernels in `N₁` and
`N₂`, `N₁` and `N₂` have the same image, and `ι : H₁ ≃* H₂` lies over the base, then `ι` carries
the elements of `H₁` lying in `N₁` to the elements of `H₂` lying in `N₂`. -/
theorem mem_iff_of_map_eq (p₁ : G₁ →* Gbar) (p₂ : G₂ →* Gbar) (hk₁ : p₁.ker ≤ N₁)
    (hk₂ : p₂.ker ≤ N₂) (hN : N₁.map p₁ = N₂.map p₂) (ι : H₁ ≃* H₂)
    (hι : ∀ x : H₁, p₂ (ι x) = p₁ x) (x : H₁) : (x : G₁) ∈ N₁ ↔ ((ι x : H₂) : G₂) ∈ N₂ := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ : p₁ x ∈ N₂.map p₂ := hN ▸ Subgroup.mem_map_of_mem p₁ hx
    have hk : ((ι x : H₂) : G₂) * y⁻¹ ∈ p₂.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hι, he, mul_inv_cancel]
    simpa using N₂.mul_mem (hk₂ hk) hy
  · intro hx
    obtain ⟨y, hy, he⟩ : p₂ (ι x) ∈ N₁.map p₁ := hN.symm ▸ Subgroup.mem_map_of_mem p₂ hx
    have hk : (x : G₁) * y⁻¹ ∈ p₁.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← hι, he, mul_inv_cancel]
    simpa using N₁.mul_mem (hk₁ hk) hy

end Base

section Transfer

variable {G₁ : Type u₁} [Group G₁] {G₂ : Type u₂} [Group G₂]
  {A₁ H₁ N₁ : Subgroup G₁} {A₂ H₂ N₂ : Subgroup G₂}
  (h₁ : IsSpecialPair A₁ H₁ N₁) (h₂ : IsSpecialPair A₂ H₂ N₂)
  {L₁ : Subgroup G₁} (hL₁ : L₁ ≤ N₁) (hLag₁ : IsLagrangian (L₁.subgroupOf N₁)) (θ₁ : L₁ →* ℂˣ)
  {L₂ : Subgroup G₂} (hL₂ : L₂ ≤ N₂) (hLag₂ : IsLagrangian (L₂.subgroupOf N₂)) (θ₂ : L₂ →* ℂˣ)
  (ι : H₁ ≃* H₂) (hιN : ∀ x : H₁, (x : G₁) ∈ N₁ ↔ ((ι x : H₂) : G₂) ∈ N₂)
  (hθι : ∀ (x : H₁) (hx₁ : (x : G₁) ∈ L₁) (hx₂ : ((ι x : H₂) : G₂) ∈ L₂),
    θ₂ ⟨ι x, hx₂⟩ = θ₁ ⟨x, hx₁⟩)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include hL₁ in
/-- Since `H₁ ∩ N₁ ≤ L₁ ≤ N₁`, `H₂ ∩ N₂ ≤ L₂` and `ι` preserves membership in `N₁`, `N₂`
(`hιN`), the hypothesis `hθι` used below says exactly that the restrictions of `θ₁` and `θ₂` to
`H₁ ∩ N₁` and `H₂ ∩ N₂` correspond under `ι`. -/
theorem congruous_iff :
    (∀ (x : H₁) (hx₁ : (x : G₁) ∈ L₁) (hx₂ : ((ι x : H₂) : G₂) ∈ L₂),
        θ₂ ⟨ι x, hx₂⟩ = θ₁ ⟨x, hx₁⟩) ↔
      ∀ (x : H₁) (hx : (x : G₁) ∈ N₁),
        θ₂ ⟨ι x, h₂.inf_le_of_isLagrangian hLag₂ ⟨(ι x).2, (hιN x).mp hx⟩⟩ =
          θ₁ ⟨x, h₁.inf_le_of_isLagrangian hLag₁ ⟨x.2, hx⟩⟩ :=
  ⟨fun hθ x _ => hθ x _ _, fun hθ x hx₁ _ => hθ x (hL₁ hx₁)⟩

include h₁ hLag₁ hL₂ hιN hθι in
/-- The pullback along `ι⁻¹` of a representation of `H₁` that is locally-`θ₁` on `L₁ ∩ H₁` is
locally-`θ₂` on `L₂ ∩ H₂`: `ι⁻¹` carries `L₂ ∩ H₂ ≤ H₂ ∩ N₂` into `H₁ ∩ N₁ ≤ L₁`. -/
theorem locallyCharacterCompatible_comp_symm {τ : Representation ℂ H₁ V}
    (hτ : LocallyCharacterCompatible L₁ H₁ θ₁ τ) :
    LocallyCharacterCompatible L₂ H₂ θ₂ (τ.comp ι.symm.toMonoidHom) := by
  intro v
  obtain ⟨m, hm⟩ := hτ v
  refine ⟨m, fun z hz => ?_⟩
  have hιx : ((ι (ι.symm ⟨z, hz⟩) : H₂) : G₂) = z := by rw [ι.apply_symm_apply]
  have hxN : ((ι.symm ⟨z, hz⟩ : H₁) : G₁) ∈ N₁ := (hιN _).mpr (by rw [hιx]; exact hL₂ z.2)
  have hxL : ((ι.symm ⟨z, hz⟩ : H₁) : G₁) ∈ L₁ :=
    h₁.inf_le_of_isLagrangian hLag₁ ⟨(ι.symm ⟨z, hz⟩).2, hxN⟩
  have e : θ₂ z = θ₁ ⟨_, hxL⟩ := by
    have h' := hθι _ hxL (by rw [hιx]; exact z.2)
    rw [← h']
    congr 1
    exact Subtype.ext hιx.symm
  rw [e]
  exact hm ⟨_, hxL⟩ (ι.symm ⟨z, hz⟩).2

/-- The representation `LR_{θ₁} π ∘ ι⁻¹` of `H₂`. -/
def transferRestriction (π : Representation ℂ G₁ V) :
    Representation ℂ H₂ (restrictCharacterPart (L₁ ⊔ H₁) L₁
      (h₁.le_centralizer_sup_of_isLagrangian hL₁ hLag₁) θ₁ π).toSubmodule :=
  (lagrangianRestriction h₁ hL₁ hLag₁ θ₁ π).comp ι.symm.toMonoidHom

include h₁ hLag₁ hL₂ hιN hθι in
theorem locallyCharacterCompatible_transferRestriction (π : Representation ℂ G₁ V) :
    LocallyCharacterCompatible L₂ H₂ θ₂ (transferRestriction h₁ hL₁ hLag₁ θ₁ ι π) :=
  locallyCharacterCompatible_comp_symm h₁ hLag₁ θ₁ hL₂ θ₂ ι hιN hθι
    (locallyCharacterCompatible_lagrangianRestriction h₁ hL₁ hLag₁ θ₁ π)

/-- Kaplan–Lapid–Zou (3.20), on objects: the transfer `LI_{θ₂} (LR_{θ₁} π ∘ ι⁻¹)` of a
representation `π` of `G₁` to `G₂`. -/
def wellMatchedTransfer (π : Representation ℂ G₁ V) :=
  lagrangianInduction h₂ hL₂ hLag₂ θ₂ (transferRestriction h₁ hL₁ hLag₁ θ₁ ι π)
    (locallyCharacterCompatible_transferRestriction h₁ hL₁ hLag₁ θ₁ hL₂ θ₂ ι hιN hθι π)

variable (hAL₂ : A₂ ≤ L₂) (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL₂)))

/-- The commutative square of Proposition 3.19: `LR_{θ₂} (T π) ≅ LR_{θ₁} π ∘ ι⁻¹`. -/
def lagrangianRestrictionWellMatchedTransferEquiv (π : Representation ℂ G₁ V) :
    (lagrangianRestriction h₂ hL₂ hLag₂ θ₂
        (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι π)).Equiv
      (transferRestriction h₁ hL₁ hLag₁ θ₁ ι π) :=
  lagrangianRestrictionInductionEquiv h₂ hL₂ hLag₂ θ₂ hAL₂ hθ₂ _ _

variable (hAc₂ : A₂ ≤ center G₂) [IsCyclic A₂] [Finite A₂]

include hAc₂ hθ₂ in
/-- The transfer is locally-`χ₂` on `Z_{N₂}(G₂) = N₂ ∩ Z(G₂)`, for the restriction `χ₂` of
`θ₂`. -/
theorem isLocallyCharacter_wellMatchedTransfer (π : Representation ℂ G₁ V) :
    IsLocallyCharacter (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι π)
      (N₂ ⊓ center G₂).subtype
      (θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂))) :=
  isLocallyCharacter_lagrangianInduction h₂ hL₂ hLag₂ θ₂ hAL₂ hθ₂ hAc₂ _ _

/-- Uniqueness: a representation `π₂` of `G₂` that is locally-`χ₂` on `Z_{N₂}(G₂)` with
`LR_{θ₂} π₂ ≅ LR_{θ₁} π ∘ ι⁻¹` is isomorphic to the transfer of `π`. -/
def equivWellMatchedTransfer (π : Representation ℂ G₁ V) {W : Type uW} [AddCommGroup W]
    [Module ℂ W] (π₂ : Representation ℂ G₂ W)
    (hπ₂ : IsLocallyCharacter π₂ (N₂ ⊓ center G₂).subtype
      (θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂))))
    (e : (lagrangianRestriction h₂ hL₂ hLag₂ θ₂ π₂).Equiv
      (transferRestriction h₁ hL₁ hLag₁ θ₁ ι π)) :
    π₂.Equiv (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι π) :=
  (lagrangianInductionRestrictionEquiv h₂ hL₂ hLag₂ θ₂ hAL₂ hθ₂ hAc₂ π₂ hπ₂).trans
    (lagrangianInductionEquivOfEquiv h₂ hL₂ hLag₂ θ₂ _ _ e)

end Transfer

section Inverse

variable {G₁ : Type u₁} [Group G₁] {G₂ : Type u₂} [Group G₂]
  {A₁ H₁ N₁ : Subgroup G₁} {A₂ H₂ N₂ : Subgroup G₂}
  (h₁ : IsSpecialPair A₁ H₁ N₁) (h₂ : IsSpecialPair A₂ H₂ N₂)
  {L₁ : Subgroup G₁} (hL₁ : L₁ ≤ N₁) (hLag₁ : IsLagrangian (L₁.subgroupOf N₁)) (θ₁ : L₁ →* ℂˣ)
  {L₂ : Subgroup G₂} (hL₂ : L₂ ≤ N₂) (hLag₂ : IsLagrangian (L₂.subgroupOf N₂)) (θ₂ : L₂ →* ℂˣ)
  (ι : H₁ ≃* H₂) (hιN : ∀ x : H₁, (x : G₁) ∈ N₁ ↔ ((ι x : H₂) : G₂) ∈ N₂)
  (hθι : ∀ (x : H₁) (hx₁ : (x : G₁) ∈ L₁) (hx₂ : ((ι x : H₂) : G₂) ∈ L₂),
    θ₂ ⟨ι x, hx₂⟩ = θ₁ ⟨x, hx₁⟩)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include hιN in
/-- `ι⁻¹` carries the elements of `H₂` lying in `N₂` to the elements of `H₁` lying in `N₁`. -/
theorem symm_mem_iff (y : H₂) : (y : G₂) ∈ N₂ ↔ ((ι.symm y : H₁) : G₁) ∈ N₁ := by
  rw [hιN, ι.apply_symm_apply]

include hθι in
/-- The characters also correspond under `ι⁻¹`. -/
theorem symm_character_eq (y : H₂) (hy₂ : (y : G₂) ∈ L₂)
    (hy₁ : ((ι.symm y : H₁) : G₁) ∈ L₁) : θ₁ ⟨ι.symm y, hy₁⟩ = θ₂ ⟨y, hy₂⟩ := by
  have hy : ((ι (ι.symm y) : H₂) : G₂) = y := by rw [ι.apply_symm_apply]
  have h' := hθι _ hy₁ (by rw [hy]; exact hy₂)
  rw [← h']
  congr 1
  exact Subtype.ext hy

variable (hAL₁ : A₁ ≤ L₁) (hθ₁ : Function.Injective (θ₁.comp (Subgroup.inclusion hAL₁)))
  (hAc₁ : A₁ ≤ center G₁) [IsCyclic A₁] [Finite A₁]
  (hAL₂ : A₂ ≤ L₂) (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL₂)))
  (hAc₂ : A₂ ≤ center G₂) [IsCyclic A₂] [Finite A₂]

/-- Kaplan–Lapid–Zou, Proposition 3.19, on objects: transferring a representation `π` of `G₁`
that is locally-`χ₁` on `Z_{N₁}(G₁)` to `G₂` along `ι` and back along `ι⁻¹` gives a
representation isomorphic to `π`. -/
def wellMatchedTransferSymmEquiv (π : Representation ℂ G₁ V)
    (hπ : IsLocallyCharacter π (N₁ ⊓ center G₁).subtype
      (θ₁.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₁)))) :
    (wellMatchedTransfer h₂ h₁ hL₂ hLag₂ θ₂ hL₁ hLag₁ θ₁ ι.symm (symm_mem_iff ι hιN)
        (symm_character_eq θ₁ θ₂ ι hθι)
        (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι π)).Equiv π :=
  ((lagrangianInductionEquivOfEquiv h₁ hL₁ hLag₁ θ₁ _ _
      (equivCompOfEq (lagrangianRestrictionWellMatchedTransferEquiv h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂
        θ₂ ι hιN hθι hAL₂ hθ₂ π) ι.symm.symm.toMonoidHom
        (lagrangianRestriction h₁ hL₁ hLag₁ θ₁ π) fun x => by
          simp [transferRestriction])).trans
    (lagrangianInductionRestrictionEquiv h₁ hL₁ hLag₁ θ₁ hAL₁ hθ₁ hAc₁ π hπ).symm)

/-- Kaplan–Lapid–Zou, Proposition 3.19, on objects, the other composite: transferring a
representation `π₂` of `G₂` that is locally-`χ₂` on `Z_{N₂}(G₂)` to `G₁` along `ι⁻¹` and back
along `ι` gives a representation isomorphic to `π₂`. -/
def wellMatchedTransferTransferSymmEquiv {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π₂ : Representation ℂ G₂ W)
    (hπ₂ : IsLocallyCharacter π₂ (N₂ ⊓ center G₂).subtype
      (θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂)))) :
    (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι
        (wellMatchedTransfer h₂ h₁ hL₂ hLag₂ θ₂ hL₁ hLag₁ θ₁ ι.symm (symm_mem_iff ι hιN)
          (symm_character_eq θ₁ θ₂ ι hθι) π₂)).Equiv π₂ :=
  wellMatchedTransferSymmEquiv h₂ h₁ hL₂ hLag₂ θ₂ hL₁ hLag₁ θ₁ ι.symm (symm_mem_iff ι hιN)
    (symm_character_eq θ₁ θ₂ ι hθι) hAL₂ hθ₂ hAc₂ hAL₁ hθ₁ π₂ hπ₂

end Inverse

end Langlands.KazhdanPatterson
