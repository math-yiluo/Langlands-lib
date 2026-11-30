import Langlands.Covering.KazhdanPatterson.WellMatchedTransfer
import Langlands.Covering.KazhdanPatterson.LagrangianSubgroupIndependence
import Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries

/-! # Properties of the transfer between well-matched special pairs

Consequences, on objects, of Kaplan–Lapid–Zou, Proposition 3.10 (1) and (3), for the Lagrangian
restriction and for the transfer (3.20) of their Proposition 3.19, and an algebraic generalization
of the compatibility of that transfer with twisting.

* The Lagrangian restriction `LR_θ π = π^(θ)|_H` carries isomorphic representations to isomorphic
  ones and satisfies `LR_{θ ω|_L} (π ω) ≅ (LR_θ π) ω|_H` for every character `ω` of `G`. If `A`
  is central, finite and cyclic, `A ≤ L` and `θ` is injective on `A`, then on representations
  `π` that are locally-`χ` on `Z_N(G)`, for the restriction `χ` of `θ`, it does not depend, up to
  isomorphism, on the Lagrangian subgroup `L` and on the character `θ` with a given restriction
  to `Z(N)`.
* The transfer `T π = LI_{θ₂} (LR_{θ₁} π ∘ ι⁻¹)` of `WellMatchedTransfer` carries isomorphic
  representations to isomorphic ones. If `A_i` is central, finite and cyclic, `A_i ≤ L_i` and
  `θ_i` is injective on `A_i`, then on representations that are locally-`χ₁` on `Z_{N₁}(G₁)` it
  does not depend, up to isomorphism, on the Lagrangian subgroups `L_i` and on the characters
  `θ_i` with given restrictions to `Z(N_i)`. If `A₂` is central, finite and cyclic, `A₂ ≤ L₂`,
  `θ₂` is injective on `A₂`, and `ω₁`, `ω₂` are characters of `G₁`, `G₂` with `ω₂ ∘ ι = ω₁` on
  `H₁` and `ω₂` trivial on `A₂`, then the transfer of `π ω₁` along `θ_i ω_i|_{L_i}` is
  isomorphic to `(T π) ω₂`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup Representation

universe u₁ u₂ uG uV uW

section Parts

variable {K : Type*} [Group K] {Y : Type*} [Group Y] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W] (j : Y →* K) (χ : Y →* ℂˣ)

/-- An isomorphism of representations maps the `χ`-part onto the `χ`-part. -/
theorem map_characterPart_eq {π : Representation ℂ K V} {π' : Representation ℂ K W}
    (e : π.Equiv π') :
    (characterPart π j χ).map (e.toLinearEquiv : V →ₗ[ℂ] W) = characterPart π' j χ := by
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact map_mem_characterPart π j χ e.toIntertwiningMap hv
  · exact ⟨e.symm w, map_mem_characterPart π' j χ e.symm.toIntertwiningMap hw,
      e.apply_symm_apply w⟩

/-- The linear isomorphism between `χ`-parts induced by an isomorphism of representations. -/
def characterPartEquivOfEquiv {π : Representation ℂ K V} {π' : Representation ℂ K W}
    (e : π.Equiv π') : characterPart π j χ ≃ₗ[ℂ] characterPart π' j χ :=
  e.toLinearEquiv.ofSubmodules _ _ (map_characterPart_eq j χ e)

@[simp]
theorem characterPartEquivOfEquiv_apply {π : Representation ℂ K V} {π' : Representation ℂ K W}
    (e : π.Equiv π') (v : characterPart π j χ) :
    (characterPartEquivOfEquiv j χ e v : W) = e v :=
  rfl

/-- Twisting by a character `ω` of `K` multiplies the character by `ω ∘ j` without changing the
part: `(π ω)^(χ · (ω ∘ j)) = π^(χ)`. -/
theorem characterPart_twist (ω : K →* ℂˣ) (π : Representation ℂ K V) :
    characterPart (twist ω π) j (χ * ω.comp j) = characterPart π j χ := by
  ext v
  rw [mem_characterPart, mem_characterPart]
  refine exists_congr fun m => forall_congr' fun y => ?_
  change (((ω (j y) : ℂ) • π (j y) -
    algebraMap ℂ (Module.End ℂ V) ((χ y : ℂ) * (ω (j y) : ℂ))) ^ m) v = 0 ↔ _
  rw [smul_sub_algebraMap_mul, smul_pow, LinearMap.smul_apply,
    smul_eq_zero_iff_right (pow_ne_zero m (ω (j y)).ne_zero)]

end Parts

section Restriction

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- The Lagrangian restrictions of isomorphic representations are isomorphic. -/
def lagrangianRestrictionEquivOfEquiv {π : Representation ℂ G V} {π' : Representation ℂ G W}
    (e : π.Equiv π') :
    (lagrangianRestriction h hLN hLag θ π).Equiv (lagrangianRestriction h hLN hLag θ π') :=
  Representation.Equiv.mk (characterPartEquivOfEquiv L.subtype θ e) fun x => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change e (π (x : G) v) = π' (x : G) (e v)
    exact LinearMap.congr_fun (e.isIntertwining' (x : G)) (v : V)

/-- The Lagrangian restriction acts on `π^(θ) ≤ V` through `π`. -/
theorem coe_lagrangianRestriction_apply (π : Representation ℂ G V) (x : H)
    (v : (restrictCharacterPart (L ⊔ H) L (h.le_centralizer_sup_of_isLagrangian hLN hLag) θ
      π).toSubmodule) :
    (lagrangianRestriction h hLN hLag θ π x v : V) = π (x : G) (v : V) :=
  rfl

/-- Twisting by a character `ω` of `G`: `LR_{θ ω|_L} (π ω) ≅ (LR_θ π) ω|_H`, by the identity of
the common underlying space `π^(θ)`. This is the counterpart for the Lagrangian restriction of
Kaplan–Lapid–Zou, (3.14) in Proposition 3.10 (6), which concerns the Lagrangian induction and
characters of the base group; here `ω` is any character of `G`. -/
def lagrangianRestrictionTwistEquiv (ω : G →* ℂˣ) (π : Representation ℂ G V) :
    (lagrangianRestriction h hLN hLag (θ * ω.comp L.subtype) (twist ω π)).Equiv
      (twist (ω.comp H.subtype) (lagrangianRestriction h hLN hLag θ π)) :=
  have hp : (restrictCharacterPart (L ⊔ H) L (h.le_centralizer_sup_of_isLagrangian hLN hLag)
      (θ * ω.comp L.subtype) (twist ω π)).toSubmodule =
      (restrictCharacterPart (L ⊔ H) L (h.le_centralizer_sup_of_isLagrangian hLN hLag) θ
        π).toSubmodule :=
    characterPart_twist L.subtype θ ω π
  Representation.Equiv.mk (LinearEquiv.ofEq _ _ hp)
    fun x => by
      refine LinearMap.ext fun v => Subtype.ext ?_
      have h₁ : (twist (ω.comp H.subtype) (lagrangianRestriction h hLN hLag θ π) x) =
          (ω (x : G) : ℂ) • lagrangianRestriction h hLN hLag θ π x :=
        rfl
      have h₂ : twist ω π (x : G) = (ω (x : G) : ℂ) • π (x : G) :=
        rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_ofEq_apply, h₁, LinearMap.smul_apply, Submodule.coe_smul,
        coe_lagrangianRestriction_apply, coe_lagrangianRestriction_apply,
        LinearEquiv.coe_ofEq_apply, h₂, LinearMap.smul_apply]

variable {L' : Subgroup G} (hL'N : L' ≤ N) (hLag' : IsLagrangian (L'.subgroupOf N))
  (θ' : L' →* ℂˣ)

include h hLag' in
/-- If `θ'` agrees with `θ` on `Z(N) = N ∩ Z_G(N)`, `A ≤ L` is central and `θ` is injective on
`A`, then `θ'` is injective on `A ≤ L'`. -/
theorem injective_comp_inclusion_of_isLagrangian (hAc : A ≤ center G) (hAL : A ≤ L)
    (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))
    (hθθ' : ∀ (x : G) (hx : x ∈ L) (hx' : x ∈ L'), x ∈ centralizer (N : Set G) →
      θ' ⟨x, hx'⟩ = θ ⟨x, hx⟩) :
    Function.Injective (θ'.comp (Subgroup.inclusion (h.le_of_isLagrangian hLag' hAc))) := by
  have he : θ'.comp (Subgroup.inclusion (h.le_of_isLagrangian hLag' hAc)) =
      θ.comp (Subgroup.inclusion hAL) :=
    MonoidHom.ext fun a => hθθ' a (hAL a.2) (h.le_of_isLagrangian hLag' hAc a.2)
      (Subgroup.center_le_centralizer _ (hAc a.2))
  rw [he]
  exact hθ

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include hAc in
/-- Derived from Kaplan–Lapid–Zou, Proposition 3.10 (1) and (3): the Lagrangian restriction, the
inverse of the Lagrangian induction, does not depend on the Lagrangian subgroup and on the
character with a given restriction to `Z(N)`. Let `A` be central, finite and cyclic, `L`, `L'`
Lagrangian subgroups of `N`, `θ` a character of `L` injective on `A ≤ L` and `θ'` a character of
`L'` agreeing with `θ` on `Z(N) = N ∩ Z_G(N)`. Then `LR_θ π ≅ LR_{θ'} π` for every
representation `π` of `G` that is locally-`χ` on `Z_N(G)` for the restriction `χ` of `θ`. -/
def lagrangianRestrictionEquivOfIsLagrangian (hAL : A ≤ L)
    (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))
    (hθθ' : ∀ (x : G) (hx : x ∈ L) (hx' : x ∈ L'), x ∈ centralizer (N : Set G) →
      θ' ⟨x, hx'⟩ = θ ⟨x, hx⟩)
    (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    (lagrangianRestriction h hLN hLag θ π).Equiv (lagrangianRestriction h hL'N hLag' θ' π) :=
  have e := (lagrangianInductionRestrictionEquiv h hLN hLag θ hAL hθ hAc π hπ).trans
    (lagrangianInductionEquivOfIsLagrangian h hLN hLag hL'N hLag' θ θ' hAc hAL hθ hθθ' _
      (locallyCharacterCompatible_lagrangianRestriction h hLN hLag θ π))
  ((lagrangianRestrictionEquivOfEquiv h hL'N hLag' θ' e).trans
    (lagrangianRestrictionInductionEquiv h hL'N hLag' θ' (h.le_of_isLagrangian hLag' hAc)
      (injective_comp_inclusion_of_isLagrangian h θ hLag' θ' hAc hAL hθ hθθ') _ _)).symm

end Restriction

section Transfer

variable {G₁ : Type u₁} [Group G₁] {G₂ : Type u₂} [Group G₂]
  {A₁ H₁ N₁ : Subgroup G₁} {A₂ H₂ N₂ : Subgroup G₂}
  (h₁ : IsSpecialPair A₁ H₁ N₁) (h₂ : IsSpecialPair A₂ H₂ N₂)
  {L₁ : Subgroup G₁} (hL₁ : L₁ ≤ N₁) (hLag₁ : IsLagrangian (L₁.subgroupOf N₁)) (θ₁ : L₁ →* ℂˣ)
  {L₂ : Subgroup G₂} (hL₂ : L₂ ≤ N₂) (hLag₂ : IsLagrangian (L₂.subgroupOf N₂)) (θ₂ : L₂ →* ℂˣ)
  (ι : H₁ ≃* H₂) (hιN : ∀ x : H₁, (x : G₁) ∈ N₁ ↔ ((ι x : H₂) : G₂) ∈ N₂)
  (hθι : ∀ (x : H₁) (hx₁ : (x : G₁) ∈ L₁) (hx₂ : ((ι x : H₂) : G₂) ∈ L₂),
    θ₂ ⟨ι x, hx₂⟩ = θ₁ ⟨x, hx₁⟩)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- The transfers of isomorphic representations are isomorphic. -/
def wellMatchedTransferEquivOfEquiv {π : Representation ℂ G₁ V} {π' : Representation ℂ G₁ W}
    (e : π.Equiv π') :
    (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι π).Equiv
      (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι π') :=
  lagrangianInductionEquivOfEquiv h₂ hL₂ hLag₂ θ₂ _ _
    (equivCompOfEq (lagrangianRestrictionEquivOfEquiv h₁ hL₁ hLag₁ θ₁ e) ι.symm.toMonoidHom
      (transferRestriction h₁ hL₁ hLag₁ θ₁ ι π') fun _ => rfl)

section Independence

variable {L₁' : Subgroup G₁} (hL₁' : L₁' ≤ N₁) (hLag₁' : IsLagrangian (L₁'.subgroupOf N₁))
  (θ₁' : L₁' →* ℂˣ)
  {L₂' : Subgroup G₂} (hL₂' : L₂' ≤ N₂) (hLag₂' : IsLagrangian (L₂'.subgroupOf N₂))
  (θ₂' : L₂' →* ℂˣ)
  (hθι' : ∀ (x : H₁) (hx₁ : (x : G₁) ∈ L₁') (hx₂ : ((ι x : H₂) : G₂) ∈ L₂'),
    θ₂' ⟨ι x, hx₂⟩ = θ₁' ⟨x, hx₁⟩)
  (hθθ₁ : ∀ (x : G₁) (hx : x ∈ L₁) (hx' : x ∈ L₁'), x ∈ centralizer (N₁ : Set G₁) →
    θ₁' ⟨x, hx'⟩ = θ₁ ⟨x, hx⟩)
  (hθθ₂ : ∀ (x : G₂) (hx : x ∈ L₂) (hx' : x ∈ L₂'), x ∈ centralizer (N₂ : Set G₂) →
    θ₂' ⟨x, hx'⟩ = θ₂ ⟨x, hx⟩)
  (hAL₁ : A₁ ≤ L₁) (hθ₁ : Function.Injective (θ₁.comp (Subgroup.inclusion hAL₁)))
  (hAc₁ : A₁ ≤ center G₁) [IsCyclic A₁] [Finite A₁]
  (hAL₂ : A₂ ≤ L₂) (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL₂)))
  (hAc₂ : A₂ ≤ center G₂) [IsCyclic A₂] [Finite A₂]

/-- Derived from Kaplan–Lapid–Zou, Proposition 3.10 (1) and (3), for the transfer (3.20) of their
Proposition 3.19: the transfer does not depend on the Lagrangian subgroups and on the characters
with given restrictions to the centers. Let `A₁`, `A₂` be central, finite and cyclic, let `θ_i`
be a character of the Lagrangian subgroup `L_i` of `N_i` injective on `A_i ≤ L_i`, with `θ₁`, `θ₂`
corresponding under `ι` on `H_i ∩ N_i`, and let `θ_i'` be characters of other Lagrangian subgroups
`L_i'` of `N_i` that agree with `θ_i` on `Z(N_i) = N_i ∩ Z_{G_i}(N_i)` and correspond under `ι` on
`H_i ∩ N_i`. Then the transfers of a representation `π` of `G₁` that is locally-`χ₁` on
`Z_{N₁}(G₁)`, for the restriction `χ₁` of `θ₁`, along `(θ₁', θ₂')` and along `(θ₁, θ₂)` are
isomorphic. -/
def wellMatchedTransferEquivOfIsLagrangian (π : Representation ℂ G₁ V)
    (hπ : IsLocallyCharacter π (N₁ ⊓ center G₁).subtype
      (θ₁.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₁)))) :
    (wellMatchedTransfer h₁ h₂ hL₁' hLag₁' θ₁' hL₂' hLag₂' θ₂' ι hιN hθι' π).Equiv
      (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι π) :=
  have hAL₂' : A₂ ≤ L₂' := h₂.le_of_isLagrangian hLag₂' hAc₂
  have hθ₂' := injective_comp_inclusion_of_isLagrangian h₂ θ₂ hLag₂' θ₂' hAc₂ hAL₂ hθ₂ hθθ₂
  have hχ₂ : θ₂'.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂')) =
      θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂)) :=
    MonoidHom.ext fun z => hθθ₂ z (inf_center_le_of_isLagrangian hLag₂ z.2)
      (inf_center_le_of_isLagrangian hLag₂' z.2) (Subgroup.center_le_centralizer _ z.2.2)
  have hT := isLocallyCharacter_wellMatchedTransfer h₁ h₂ hL₁' hLag₁' θ₁' hL₂' hLag₂' θ₂' ι hιN
    hθι' hAL₂' hθ₂' hAc₂ π
  have hT' : IsLocallyCharacter
      (wellMatchedTransfer h₁ h₂ hL₁' hLag₁' θ₁' hL₂' hLag₂' θ₂' ι hιN hθι' π)
      (N₂ ⊓ center G₂).subtype
      (θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂))) := hχ₂ ▸ hT
  equivWellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι hAL₂ hθ₂ hAc₂ π _ hT'
    ((lagrangianRestrictionEquivOfIsLagrangian h₂ hL₂ hLag₂ θ₂ hL₂' hLag₂' θ₂' hAc₂ hAL₂ hθ₂
        hθθ₂ _ hT').trans
      ((lagrangianRestrictionWellMatchedTransferEquiv h₁ h₂ hL₁' hLag₁' θ₁' hL₂' hLag₂' θ₂' ι
          hιN hθι' hAL₂' hθ₂' π).trans
        (equivCompOfEq
          (lagrangianRestrictionEquivOfIsLagrangian h₁ hL₁ hLag₁ θ₁ hL₁' hLag₁' θ₁' hAc₁ hAL₁
            hθ₁ hθθ₁ π hπ).symm
          ι.symm.toMonoidHom (transferRestriction h₁ hL₁ hLag₁ θ₁ ι π) fun _ => rfl)))

end Independence

section Twist

variable (ω₁ : G₁ →* ℂˣ) (ω₂ : G₂ →* ℂˣ) (hω : ∀ x : H₁, ω₂ ((ι x : H₂) : G₂) = ω₁ (x : G₁))

include hθι hω in
/-- If `θ₁`, `θ₂` correspond under `ι` and `ω₂ ∘ ι = ω₁` on `H₁`, then `θ₁ ω₁|_{L₁}` and
`θ₂ ω₂|_{L₂}` correspond under `ι`. -/
theorem twist_congruous : ∀ (x : H₁) (hx₁ : (x : G₁) ∈ L₁) (hx₂ : ((ι x : H₂) : G₂) ∈ L₂),
    (θ₂ * ω₂.comp L₂.subtype) ⟨ι x, hx₂⟩ = (θ₁ * ω₁.comp L₁.subtype) ⟨x, hx₁⟩ := by
  intro x hx₁ hx₂
  rw [MonoidHom.mul_apply, MonoidHom.mul_apply, hθι x hx₁ hx₂]
  exact congrArg _ (hω x)

include hω in
/-- `(LR_{θ₁} π ∘ ι⁻¹) ω₂|_{H₂} = (LR_{θ₁} π ω₁|_{H₁}) ∘ ι⁻¹` when `ω₂ ∘ ι = ω₁` on `H₁`. -/
theorem twist_transferRestriction (π : Representation ℂ G₁ V) :
    twist (ω₂.comp H₂.subtype) (transferRestriction h₁ hL₁ hLag₁ θ₁ ι π) =
      (twist (ω₁.comp H₁.subtype) (lagrangianRestriction h₁ hL₁ hLag₁ θ₁ π)).comp
        ι.symm.toMonoidHom := by
  refine MonoidHom.ext fun y => ?_
  change (ω₂ (y : G₂) : ℂ) • lagrangianRestriction h₁ hL₁ hLag₁ θ₁ π (ι.symm y) =
    (ω₁ ((ι.symm y : H₁) : G₁) : ℂ) • lagrangianRestriction h₁ hL₁ hLag₁ θ₁ π (ι.symm y)
  rw [← hω (ι.symm y), ι.apply_symm_apply]

variable (hAL₂ : A₂ ≤ L₂) (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL₂)))
  (hAc₂ : A₂ ≤ center G₂) [IsCyclic A₂] [Finite A₂]

include hAc₂ hθ₂ in
/-- An algebraic generalization of Kaplan–Lapid–Zou, Proposition 3.19, compatibility with
twisting: let `A₂` be central, finite and cyclic, `θ₂` injective on `A₂ ≤ L₂`, and let `ω₁`, `ω₂`
be characters of `G₁`, `G₂` with `ω₂ ∘ ι = ω₁` on `H₁` and `ω₂` trivial on `A₂`. Then for every
representation `π` of `G₁`, the transfer of `π ω₁` along the characters `θ₁ ω₁|_{L₁}`,
`θ₂ ω₂|_{L₂}` is isomorphic to `(T π) ω₂`. The source takes `ω_i` to be the pullbacks of one
character of the common base group, which satisfy these conditions when `ι` lies over the
base. -/
def wellMatchedTransferTwistEquiv (hωA₂ : ∀ a ∈ A₂, ω₂ a = 1) (π : Representation ℂ G₁ V) :
    (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ (θ₁ * ω₁.comp L₁.subtype) hL₂ hLag₂
        (θ₂ * ω₂.comp L₂.subtype) ι hιN (twist_congruous θ₁ θ₂ ι hθι ω₁ ω₂ hω)
        (twist ω₁ π)).Equiv
      (twist ω₂ (wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι π)) :=
  have hθ₂ω : Function.Injective ((θ₂ * ω₂.comp L₂.subtype).comp (Subgroup.inclusion hAL₂)) := by
    have he : (θ₂ * ω₂.comp L₂.subtype).comp (Subgroup.inclusion hAL₂) =
        θ₂.comp (Subgroup.inclusion hAL₂) := MonoidHom.ext fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Subgroup.coe_inclusion, hωA₂ a a.2, mul_one, MonoidHom.comp_apply]
    rw [he]
    exact hθ₂
  have hT := (isLocallyCharacter_wellMatchedTransfer h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN hθι
    hAL₂ hθ₂ hAc₂ π).twist ω₂
  have hχ : (θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂))) *
      ω₂.comp (N₂ ⊓ center G₂).subtype =
      (θ₂ * ω₂.comp L₂.subtype).comp
        (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂)) :=
    MonoidHom.ext fun _ => rfl
  (equivWellMatchedTransfer h₁ h₂ hL₁ hLag₁ (θ₁ * ω₁.comp L₁.subtype) hL₂ hLag₂
    (θ₂ * ω₂.comp L₂.subtype) ι hιN (twist_congruous θ₁ θ₂ ι hθι ω₁ ω₂ hω) hAL₂ hθ₂ω hAc₂
    (twist ω₁ π) _ (hχ ▸ hT)
    ((lagrangianRestrictionTwistEquiv h₂ hL₂ hLag₂ θ₂ ω₂ _).trans
      ((twistEquiv (ω₂.comp H₂.subtype)
          (lagrangianRestrictionWellMatchedTransferEquiv h₁ h₂ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ ι hιN
            hθι hAL₂ hθ₂ π)).trans
        ((equivOfRepresentationEq
            (twist_transferRestriction h₁ hL₁ hLag₁ θ₁ ι ω₁ ω₂ hω π)).trans
          (equivCompOfEq (lagrangianRestrictionTwistEquiv h₁ hL₁ hLag₁ θ₁ ω₁ π).symm
            ι.symm.toMonoidHom _ fun _ => rfl))))).symm

end Twist

end Transfer

end Langlands.KazhdanPatterson
