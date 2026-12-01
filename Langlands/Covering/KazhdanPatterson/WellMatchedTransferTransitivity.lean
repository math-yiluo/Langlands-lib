import Langlands.Covering.KazhdanPatterson.WellMatchedTransferComposition
import Langlands.Covering.KazhdanPatterson.WellMatchedTransferPairIndependence

/-! # Transitivity of the well-matched transfer

Kaplan–Lapid–Zou, Corollary 3.21, on objects. Let `(H₁, N₁)`, `(H₂, N₂)`, `(H₃, N₃)` be special
pairs in groups `G₁`, `G₂`, `G₃`, and let `(H₂', N₂')`, `(H₃', N₃')` be special pairs in `G₂`, `G₃`
with `H_i ≤ H_i'` and `N_i' ≤ N_i`. Let `ι₁₂ : H₁ ≃* H₂`, `ι₂₃ : H₂ ≃* H₃` and `ι₁₃ : H₁ ≃* H₃`
be isomorphisms with `ι₁₃ = ι₂₃ ∘ ι₁₂`, where `ι₂₃` is the restriction of `ι₂₃' : H₂' ≃* H₃'`.
Then the transfer from `G₁` to `G₃` through `(H₁, N₁)` and `(H₃, N₃)` is isomorphic to the
transfer from `G₁` to `G₂` through `(H₁, N₁)` and `(H₂, N₂)` followed by the transfer from `G₂` to
`G₃` through `(H₂', N₂')` and `(H₃', N₃')`.

The transfers are the Library's `wellMatchedTransfer`, defined with explicit Lagrangian subgroups
and characters. For `G₁` these are a Lagrangian subgroup `L₁` of `N₁` and a character `θ₁` of
`L₁`. For `i = 2, 3` they are chosen as in `wellMatchedTransferPairEquiv`: `P_i` is a Lagrangian
subgroup of `N_i ∩ H_i'`, `L_i` a Lagrangian subgroup of `N_i'`, `θ_i` a character of `P_i L_i`;
the transfers through `(H_i, N_i)` use `P_i L_i` and `θ_i`, those through `(H_i', N_i')` use `L_i`
and the restriction `θ_i'` of `θ_i` to `L_i`.

The proof follows the source: the composite `T₂₃ ∘ T₁₂` of the transfers through `(H_i, N_i)` is
`T₁₃` (`wellMatchedTransferCompEquiv`, "immediate from (3.20)"), and `T₂₃` agrees with the
transfer `T₂₃'` through `(H_i', N_i')` on the representations `T₁₂ π`, which are locally-`χ₂`
on `Z_{N₂}(G₂)` (`wellMatchedTransferPairEquiv`, Lemma 3.20). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe u₁ u₂ u₃ uV

variable {G₁ : Type u₁} [Group G₁] {G₂ : Type u₂} [Group G₂] {G₃ : Type u₃} [Group G₃]
  {A₁ H₁ N₁ : Subgroup G₁} {A₂ H₂' N₂' H₂ N₂ : Subgroup G₂} {A₃ H₃' N₃' H₃ N₃ : Subgroup G₃}
  (h₁ : IsSpecialPair A₁ H₁ N₁)
  (h₂' : IsSpecialPair A₂ H₂' N₂') (h₂ : IsSpecialPair A₂ H₂ N₂)
  (h₃' : IsSpecialPair A₃ H₃' N₃') (h₃ : IsSpecialPair A₃ H₃ N₃)
  (hH₂ : H₂ ≤ H₂') (hN₂ : N₂' ≤ N₂) (hH₃ : H₃ ≤ H₃') (hN₃ : N₃' ≤ N₃)
  {L₁ : Subgroup G₁} (hL₁ : L₁ ≤ N₁) (hLag₁ : IsLagrangian (L₁.subgroupOf N₁)) (θ₁ : L₁ →* ℂˣ)
  {P₂ L₂ : Subgroup G₂} (hP₂ : P₂ ≤ N₂ ⊓ H₂') (hLagP₂ : IsLagrangian (P₂.subgroupOf (N₂ ⊓ H₂')))
  (hL₂ : L₂ ≤ N₂') (hLag₂ : IsLagrangian (L₂.subgroupOf N₂')) (θ₂ : (P₂ ⊔ L₂ : Subgroup G₂) →* ℂˣ)
  {P₃ L₃ : Subgroup G₃} (hP₃ : P₃ ≤ N₃ ⊓ H₃') (hLagP₃ : IsLagrangian (P₃.subgroupOf (N₃ ⊓ H₃')))
  (hL₃ : L₃ ≤ N₃') (hLag₃ : IsLagrangian (L₃.subgroupOf N₃')) (θ₃ : (P₃ ⊔ L₃ : Subgroup G₃) →* ℂˣ)
  (ι₁₂ : H₁ ≃* H₂) (hι₁₂ : ∀ x : H₁, (x : G₁) ∈ N₁ ↔ ((ι₁₂ x : H₂) : G₂) ∈ N₂)
  (hθ₁₂ : ∀ (x : H₁) (hx₁ : (x : G₁) ∈ L₁) (hx₂ : ((ι₁₂ x : H₂) : G₂) ∈ P₂ ⊔ L₂),
    θ₂ ⟨ι₁₂ x, hx₂⟩ = θ₁ ⟨x, hx₁⟩)
  (ι₂₃' : H₂' ≃* H₃') (ι₂₃ : H₂ ≃* H₃)
  (hιι' : ∀ x : H₂, ((ι₂₃ x : H₃) : G₃) = (ι₂₃' (Subgroup.inclusion hH₂ x) : G₃))
  (hιP : ∀ x : H₂', (x : G₂) ∈ P₂ ↔ ((ι₂₃' x : H₃') : G₃) ∈ P₃)
  (hθιP : ∀ (x : H₂') (hx₂ : (x : G₂) ∈ P₂) (hx₃ : ((ι₂₃' x : H₃') : G₃) ∈ P₃),
    θ₃ ⟨ι₂₃' x, mem_sup_left hx₃⟩ = θ₂ ⟨x, mem_sup_left hx₂⟩)
  (hι'N : ∀ x : H₂', (x : G₂) ∈ N₂' ↔ ((ι₂₃' x : H₃') : G₃) ∈ N₃')
  (hι₂₃ : ∀ x : H₂, (x : G₂) ∈ N₂ ↔ ((ι₂₃ x : H₃) : G₃) ∈ N₃)
  (ι₁₃ : H₁ ≃* H₃) (hι₁₃ : ∀ x : H₁, ι₁₃ x = ι₂₃ (ι₁₂ x))
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include hι₁₂ hι₂₃ hι₁₃ in
/-- If `ι₁₃ = ι₂₃ ∘ ι₁₂`, where `ι₁₂` matches `N₁` with `N₂` and `ι₂₃` matches `N₂` with `N₃`, then
`ι₁₃` matches `N₁` with `N₃`. -/
theorem mem_iff_of_comp (x : H₁) : (x : G₁) ∈ N₁ ↔ ((ι₁₃ x : H₃) : G₃) ∈ N₃ := by
  rw [hι₁₃]
  exact (hι₁₂ x).trans (hι₂₃ (ι₁₂ x))

include h₂ h₂' hN₂ hL₁ hP₂ hLagP₂ hL₂ hLag₂ hι₁₂ hθ₁₂ hιι' hιP hθιP hι₁₃ in
/-- Under the hypotheses of `wellMatchedTransferTransEquiv`, `θ₃ ∘ ι₁₃ = θ₁` on the elements of
`H₁` lying in `L₁` and mapped into `P₃ L₃`: the congruence hypothesis of the transfer from `G₁` to
`G₃`. For `x ∈ L₁ ∩ H₁`, `ι₁₂ x` lies in `H₂ ∩ N₂ ≤ P₂ L₂`, so `θ₂ (ι₁₂ x) = θ₁ x` (`hθ₁₂`) and
`θ₃ (ι₂₃ (ι₁₂ x)) = θ₂ (ι₁₂ x)` (`congruous_sup`). -/
theorem character_eq_of_comp (x : H₁) (hx₁ : (x : G₁) ∈ L₁)
    (hx₃ : ((ι₁₃ x : H₃) : G₃) ∈ P₃ ⊔ L₃) : θ₃ ⟨ι₁₃ x, hx₃⟩ = θ₁ ⟨x, hx₁⟩ := by
  obtain rfl : ι₁₃ = ι₁₂.trans ι₂₃ := MulEquiv.ext hι₁₃
  exact trans_character_eq h₂ hL₁ θ₁ (h₂'.isLagrangian_sup hN₂ hP₂ hLagP₂ hL₂ hLag₂) θ₂ θ₃
    ι₁₂ hι₁₂ hθ₁₂ ι₂₃ (congruous_sup h₂ hH₂ hN₂ hP₂ hLagP₂ hL₂ θ₂ θ₃ ι₂₃' ι₂₃ hιι' hιP hθιP)
    x hx₁ hx₃

variable (hAL₂ : A₂ ≤ L₂)
  (hθ₂ : Function.Injective ((θ₂.comp (Subgroup.inclusion le_sup_right)).comp
    (Subgroup.inclusion hAL₂)))
  (hAc₂ : A₂ ≤ center G₂) [IsCyclic A₂] [Finite A₂]

omit [IsCyclic A₂] [Finite A₂] in
include hθ₂ in
/-- The injectivity of `θ₂'` on `A₂ ≤ L₂` is the injectivity of `θ₂` on `A₂ ≤ P₂ L₂`. -/
theorem injective_comp_inclusion_sup_right :
    Function.Injective (θ₂.comp (Subgroup.inclusion (hAL₂.trans le_sup_right))) :=
  fun _ _ h => hθ₂ h

/-- An algebraic generalization of Kaplan–Lapid–Zou, Corollary 3.21, on objects. Let `(H_i, N_i)`
be special pairs with kernel `A_i` in `G_i` for `i = 1, 2, 3`, and `(H_i', N_i')` special pairs
with kernel `A_i` in `G_i` for `i = 2, 3`, with `H_i ≤ H_i'` and `N_i' ≤ N_i`. Let `L₁` be a
Lagrangian subgroup of `N₁` with a character `θ₁`, and for `i = 2, 3` let `P_i` be a Lagrangian
subgroup of `N_i ∩ H_i'`, `L_i` a Lagrangian subgroup of `N_i'` and `θ_i` a character of `P_i L_i`,
with restriction `θ_i'` to `L_i`. Let `ι₁₂ : H₁ ≃* H₂` match `N₁` with `N₂` and `θ₁` with `θ₂`,
let `ι₂₃ : H₂ ≃* H₃` be the restriction of `ι₂₃' : H₂' ≃* H₃'` and match `N₂` with `N₃`, where
`ι₂₃'` matches `N₂'` with `N₃'` and `P₂` with `P₃`, with `θ₃ ∘ ι₂₃' = θ₂` on `P₂`, and let
`ι₁₃ = ι₂₃ ∘ ι₁₂`. Assume `A₂ ≤ L₂`, `θ₂'` injective on `A₂`, and `A₂` central, finite and cyclic.
Then for every representation `π` of `G₁`, the transfer of `π` to `G₃` through `(H₁, N₁)` and
`(H₃, N₃)` along `ι₁₃` (with `L₁`, `θ₁` and `P₃ L₃`, `θ₃`) is isomorphic to the transfer through
`(H₂', N₂')` and `(H₃', N₃')` along `ι₂₃'` (with `L₂`, `θ₂'` and `L₃`, `θ₃'`) of the transfer of
`π` to `G₂` through `(H₁, N₁)` and `(H₂, N₂)` along `ι₁₂` (with `L₁`, `θ₁` and `P₂ L₂`, `θ₂`). -/
def wellMatchedTransferTransEquiv (π : Representation ℂ G₁ V) :
    (wellMatchedTransfer h₁ h₃ hL₁ hLag₁ θ₁ (seesawLagrangian_le hN₃ hP₃ hL₃)
        (h₃'.isLagrangian_sup hN₃ hP₃ hLagP₃ hL₃ hLag₃) θ₃ ι₁₃
        (mem_iff_of_comp ι₁₂ hι₁₂ ι₂₃ hι₂₃ ι₁₃ hι₁₃)
        (character_eq_of_comp h₂' h₂ hH₂ hN₂ hL₁ θ₁ hP₂ hLagP₂ hL₂ hLag₂ θ₂ θ₃ ι₁₂ hι₁₂ hθ₁₂
          ι₂₃' ι₂₃ hιι' hιP hθιP ι₁₃ hι₁₃) π).Equiv
      (wellMatchedTransfer h₂' h₃' hL₂ hLag₂ (θ₂.comp (Subgroup.inclusion le_sup_right)) hL₃
        hLag₃ (θ₃.comp (Subgroup.inclusion le_sup_right)) ι₂₃' hι'N
        (congruous_sup_right h₂' hN₂ hLagP₂ hL₂ θ₂ θ₃ ι₂₃' hιP hθιP)
        (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ (seesawLagrangian_le hN₂ hP₂ hL₂)
          (h₂'.isLagrangian_sup hN₂ hP₂ hLagP₂ hL₂ hLag₂) θ₂ ι₁₂ hι₁₂ hθ₁₂ π)) := by
  have e : ι₁₃ = ι₁₂.trans ι₂₃ := MulEquiv.ext hι₁₃
  subst e
  exact (wellMatchedTransferCompEquiv h₁ h₂ h₃ hL₁ hLag₁ θ₁ (seesawLagrangian_le hN₂ hP₂ hL₂)
      (h₂'.isLagrangian_sup hN₂ hP₂ hLagP₂ hL₂ hLag₂) θ₂ (seesawLagrangian_le hN₃ hP₃ hL₃)
      (h₃'.isLagrangian_sup hN₃ hP₃ hLagP₃ hL₃ hLag₃) θ₃ ι₁₂ hι₁₂ hθ₁₂ ι₂₃ hι₂₃
      (congruous_sup h₂ hH₂ hN₂ hP₂ hLagP₂ hL₂ θ₂ θ₃ ι₂₃' ι₂₃ hιι' hιP hθιP)
      (hAL₂.trans le_sup_right) (injective_comp_inclusion_sup_right θ₂ hAL₂ hθ₂) π).symm.trans
    (wellMatchedTransferPairEquiv h₂' h₂ h₃' h₃ hH₂ hN₂ hH₃ hN₃ hP₂ hLagP₂ hL₂ hLag₂ θ₂ hP₃
      hLagP₃ hL₃ hLag₃ θ₃ ι₂₃' ι₂₃ hιι' hιP hθιP hι'N hι₂₃ hAL₂ hθ₂ hAc₂ _
      (isLocallyCharacter_wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁
        (seesawLagrangian_le hN₂ hP₂ hL₂) (h₂'.isLagrangian_sup hN₂ hP₂ hLagP₂ hL₂ hLag₂) θ₂
        ι₁₂ hι₁₂ hθ₁₂ (hAL₂.trans le_sup_right) (injective_comp_inclusion_sup_right θ₂ hAL₂ hθ₂)
        hAc₂ π)).symm

end Langlands.KazhdanPatterson
