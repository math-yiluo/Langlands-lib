import Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries
import Langlands.Representation.CommutatorTwistModel

/-! # Lagrangian inductions as an orbit of twists

Kaplan–Lapid–Zou, Proposition 3.10 (7), on objects. Let `A`, `H`, `N` be subgroups of a group `G`
forming a special pair (`IsSpecialPair A H N`; `A` plays the role of the kernel of the covering),
`L ≤ N` a Lagrangian subgroup of `N`, `θ` a character of `L` and `τ` a representation of `H` that
is locally-`θ` on `L ∩ H`. Suppose that `G / H` is abelian, that is,
every commutator of `G` lies in `H`. Then the Lagrangian inductions `Ind_{LH}^G τ[θ']`, for the
characters `θ'` of `L` that agree with `θ` on `L ∩ H`, are up to isomorphism exactly the twists
`(Ind_{LH}^G τ[θ]) ω` by the characters `ω` of `G` trivial on `H`. Neither `τ` irreducible nor
`θ` genuine is assumed. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uV

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- For a character `ω` of `G` trivial on `H`, the character `θ ω|_L` agrees with `θ` on
`L ∩ H`. -/
theorem mul_comp_subtype_eqOn_inf (ω : G →* ℂˣ) (hωH : ∀ x ∈ H, ω x = 1) :
    ∀ z : L, (z : G) ∈ H → (θ * ω.comp L.subtype) z = θ z := fun z hz => by
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, hωH z hz, mul_one]

/-- Kaplan–Lapid–Zou, relation (3.14) of Proposition 3.10 (6), for a character `ω` of `G`
trivial on `H`, so that `τ ω|_H = τ`: `(Ind_{LH}^G τ[θ]) ω ≅ Ind_{LH}^G τ[θ ω|_L]`. -/
def twistLagrangianInductionEquivOfTrivialOn (ω : G →* ℂˣ) (hωH : ∀ x ∈ H, ω x = 1)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible L H θ τ) :
    (twist ω (lagrangianInduction h hLN hLag θ τ hτ)).Equiv
      (lagrangianInduction h hLN hLag (θ * ω.comp L.subtype) τ
        (hτ.congr (mul_comp_subtype_eqOn_inf θ ω hωH))) :=
  have hτω : twist (ω.comp H.subtype) τ = τ := by
    have : ω.comp H.subtype = 1 := MonoidHom.ext fun x => hωH x x.2
    rw [this, twist_one]
  (lagrangianInductionTwistEquiv h hLN hLag θ ω τ hτ).symm.trans
    (lagrangianInductionEquivOfEquiv h hLN hLag (θ * ω.comp L.subtype) (hτ.twist ω)
      (hτ.congr (mul_comp_subtype_eqOn_inf θ ω hωH)) (equivOfRepresentationEq hτω))

/-- If every commutator of `G` lies in `H`, every character `θ'` of `L` that agrees with `θ` on
`L ∩ H` is `θ ω|_L` for a character `ω` of `G` trivial on `H`. -/
theorem exists_eq_mul_comp_subtype_of_eqOn_inf (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    {θ' : L →* ℂˣ} (hθ' : ∀ z : L, (z : G) ∈ H → θ' z = θ z) :
    ∃ ω : G →* ℂˣ, (∀ x ∈ H, ω x = 1) ∧ θ' = θ * ω.comp L.subtype := by
  obtain ⟨ω, hωL, hωH⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ) H L hH
    (θ' * θ⁻¹) fun z hz => by
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hθ' z hz, mul_inv_cancel]
  refine ⟨ω, hωH, MonoidHom.ext fun z => ?_⟩
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, hωL z,
    MonoidHom.mul_apply, MonoidHom.inv_apply, mul_comm (θ' z), ← mul_assoc, mul_inv_cancel,
    one_mul]

include h hLN hLag in
/-- If `θ' = θ ω|_L` for a character `ω` of `G` trivial on `H`, then
`Ind_{LH}^G τ[θ'] ≅ (Ind_{LH}^G τ[θ]) ω`. -/
def lagrangianInductionEquivTwistOfEq {θ' : L →* ℂˣ} (ω : G →* ℂˣ) (hωH : ∀ x ∈ H, ω x = 1)
    (e : θ' = θ * ω.comp L.subtype) (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) (hτ' : LocallyCharacterCompatible L H θ' τ) :
    (lagrangianInduction h hLN hLag θ' τ hτ').Equiv
      (twist ω (lagrangianInduction h hLN hLag θ τ hτ)) := by
  subst e
  exact (twistLagrangianInductionEquivOfTrivialOn h hLN hLag θ ω hωH τ hτ).symm

/-- If every commutator of `G` lies in `H` and `θ'` is a character of `L` agreeing with `θ` on
`L ∩ H`, a chosen character `ω` of `G`, trivial on `H`, with `θ' = θ ω|_L`. -/
def twistCharacterOfEqOnInf (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H) {θ' : L →* ℂˣ}
    (hθ' : ∀ z : L, (z : G) ∈ H → θ' z = θ z) : G →* ℂˣ :=
  (exists_eq_mul_comp_subtype_of_eqOn_inf θ hH hθ').choose

theorem twistCharacterOfEqOnInf_eq_one (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    {θ' : L →* ℂˣ} (hθ' : ∀ z : L, (z : G) ∈ H → θ' z = θ z) :
    ∀ x ∈ H, twistCharacterOfEqOnInf θ hH hθ' x = 1 :=
  (exists_eq_mul_comp_subtype_of_eqOn_inf θ hH hθ').choose_spec.1

theorem eq_mul_twistCharacterOfEqOnInf (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    {θ' : L →* ℂˣ} (hθ' : ∀ z : L, (z : G) ∈ H → θ' z = θ z) :
    θ' = θ * (twistCharacterOfEqOnInf θ hH hθ').comp L.subtype :=
  (exists_eq_mul_comp_subtype_of_eqOn_inf θ hH hθ').choose_spec.2

/-- Kaplan–Lapid–Zou, Proposition 3.10 (7), on objects: if every commutator of `G` lies in `H`
and `θ'` is a character of `L` agreeing with `θ` on `L ∩ H`, then `Ind_{LH}^G τ[θ']` is
isomorphic to the twist `(Ind_{LH}^G τ[θ]) ω` by the character `ω = twistCharacterOfEqOnInf`
of `G`, which is trivial on `H`. -/
def lagrangianInductionEquivTwistOfEqOnInf (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    {θ' : L →* ℂˣ} (hθ' : ∀ z : L, (z : G) ∈ H → θ' z = θ z) (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    (lagrangianInduction h hLN hLag θ' τ (hτ.congr hθ')).Equiv
      (twist (twistCharacterOfEqOnInf θ hH hθ') (lagrangianInduction h hLN hLag θ τ hτ)) :=
  lagrangianInductionEquivTwistOfEq h hLN hLag θ _ (twistCharacterOfEqOnInf_eq_one θ hH hθ')
    (eq_mul_twistCharacterOfEqOnInf θ hH hθ') τ hτ (hτ.congr hθ')

/-- Kaplan–Lapid–Zou, Proposition 3.10 (7), on objects: if every commutator of `G` lies in `H`
and `θ'` is a character of `L` agreeing with `θ` on `L ∩ H`, then `Ind_{LH}^G τ[θ']` is
isomorphic to the twist `(Ind_{LH}^G τ[θ]) ω` by a character `ω` of `G` trivial on `H`. -/
theorem exists_lagrangianInduction_equiv_twist (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    {θ' : L →* ℂˣ} (hθ' : ∀ z : L, (z : G) ∈ H → θ' z = θ z) (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    ∃ ω : G →* ℂˣ, (∀ x ∈ H, ω x = 1) ∧
      Nonempty ((lagrangianInduction h hLN hLag θ' τ (hτ.congr hθ')).Equiv
        (twist ω (lagrangianInduction h hLN hLag θ τ hτ))) := by
  exact ⟨twistCharacterOfEqOnInf θ hH hθ', twistCharacterOfEqOnInf_eq_one θ hH hθ',
    ⟨lagrangianInductionEquivTwistOfEqOnInf h hLN hLag θ hH hθ' τ hτ⟩⟩

/-- Kaplan–Lapid–Zou, Proposition 3.10 (7), on objects: if every commutator of `G` lies in `H`,
the isomorphism classes of the Lagrangian inductions `Ind_{LH}^G τ[θ']`, for the characters `θ'`
of `L` agreeing with `θ` on `L ∩ H`, are those of the twists `(Ind_{LH}^G τ[θ]) ω` by the
characters `ω` of `G` trivial on `H`. -/
theorem lagrangianInduction_twist_orbit (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible L H θ τ) :
    (∀ (θ' : L →* ℂˣ) (hθ' : ∀ z : L, (z : G) ∈ H → θ' z = θ z),
      ∃ ω : G →* ℂˣ, (∀ x ∈ H, ω x = 1) ∧
        Nonempty ((lagrangianInduction h hLN hLag θ' τ (hτ.congr hθ')).Equiv
          (twist ω (lagrangianInduction h hLN hLag θ τ hτ)))) ∧
    ∀ ω : G →* ℂˣ, (∀ x ∈ H, ω x = 1) →
      ∃ (θ' : L →* ℂˣ) (hθ' : ∀ z : L, (z : G) ∈ H → θ' z = θ z),
        Nonempty ((twist ω (lagrangianInduction h hLN hLag θ τ hτ)).Equiv
          (lagrangianInduction h hLN hLag θ' τ (hτ.congr hθ'))) :=
  ⟨fun _ hθ' => exists_lagrangianInduction_equiv_twist h hLN hLag θ hH hθ' τ hτ,
    fun ω hωH => ⟨θ * ω.comp L.subtype, mul_comp_subtype_eqOn_inf θ ω hωH,
      ⟨twistLagrangianInductionEquivOfTrivialOn h hLN hLag θ ω hωH τ hτ⟩⟩⟩

end Langlands.KazhdanPatterson
