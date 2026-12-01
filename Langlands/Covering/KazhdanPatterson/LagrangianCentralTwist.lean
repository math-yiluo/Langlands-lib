import Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries
import Langlands.Covering.KazhdanPatterson.SpecialPairDuality
import Langlands.Representation.CommutatorTwistModel

/-! # Twisting by characters of `G / H` through `Z_N(G) H / H`

Kaplan–Lapid–Zou, Remark 3.11, on objects. Let `A`, `H`, `N` be subgroups of a group `G` forming
a special pair (`IsSpecialPair A H N`; `A` plays the role of the kernel of the covering), with
`A` central, finite and cyclic, `L ≤ N` a Lagrangian subgroup of `N` containing `A`, and `θ` a
character of `L` injective on `A`. Let `π` be a representation of `G` that is locally-`χ` on
`Z_N(G) = N ∩ Z(G)` for the restriction `χ` of `θ`. Then for characters `ω`, `ω'` of `G` trivial
on `H`, the twists `π ω` and `π ω'` are isomorphic as soon as `ω` and `ω'` agree on `Z_N(G)`. If
moreover every commutator of `G` lies in `H` (`Γ = G / H` is abelian), every character of
`Z_N(G)` trivial on `Z_N(G) ∩ H` extends to a character of `G` trivial on `H`; so twisting by a
character `c` of `Γ' = Z_N(G) H / H`, through any such extension, is defined up to isomorphism,
and the twists of `π` by the characters of `Γ` are, up to isomorphism, its twists by the
characters of `Γ'`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uV

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- If every commutator of `G` lies in `H`, a character `c` of `Z_N(G) = N ∩ Z(G)` that is
trivial on `Z_N(G) ∩ H` extends to a character of `G` trivial on `H`. -/
theorem exists_extend_inf_center (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    (c : (N ⊓ center G : Subgroup G) →* ℂˣ) (hc : ∀ z : (N ⊓ center G : Subgroup G),
      (z : G) ∈ H → c z = 1) :
    ∃ ω : G →* ℂˣ, (∀ z : (N ⊓ center G : Subgroup G), ω z = c z) ∧ ∀ x ∈ H, ω x = 1 :=
  CommutatorTwistModel.exists_extend_character (E := ℂ) H (N ⊓ center G) hH c hc

variable (hAL : A ≤ L) (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))
  (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include h hAc in
/-- Characters of `G` trivial on `H` that agree on `Z_N(G)` agree on `Z(N)`: by (3.9g),
`Z_G(N) = Z_N(G) H`. -/
theorem IsSpecialPair.eqOn_centralizer_of_eqOn_inf_center {ω ω' : G →* ℂˣ}
    (hωH : ∀ x ∈ H, ω x = 1) (hω'H : ∀ x ∈ H, ω' x = 1)
    (hωZ : ∀ z ∈ N ⊓ center G, ω z = ω' z) :
    ∀ z ∈ N, z ∈ centralizer (N : Set G) → ω z = ω' z := fun z _ hz => by
  have := h.normal
  rw [h.centralizer_right_eq_sup_center hAc] at hz
  obtain ⟨a, ha, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hz
  rw [map_mul, map_mul, hωH y hy, hω'H y hy, hωZ a ha]

include hθ hAc in
/-- Kaplan–Lapid–Zou, Remark 3.11: for a representation `π` of `G` that is locally-`χ` on
`Z_N(G)` for the restriction `χ` of `θ`, and characters `ω`, `ω'` of `G` trivial on `H` that agree
on `Z_N(G)`, the twists `π ω` and `π ω'` are isomorphic. -/
def twistEquivTwistOfEqOnInfCenter {ω ω' : G →* ℂˣ} (hωH : ∀ x ∈ H, ω x = 1)
    (hω'H : ∀ x ∈ H, ω' x = 1) (hωZ : ∀ z ∈ N ⊓ center G, ω z = ω' z)
    (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    (twist ω π).Equiv (twist ω' π) :=
  twistEquivTwistOfEqOn h hLN hLag θ ω hAL hθ hAc ω' (fun x hx => by rw [hωH x hx, hω'H x hx])
    (h.eqOn_centralizer_of_eqOn_inf_center hAc hωH hω'H hωZ) π hπ

/-- If every commutator of `G` lies in `H`, a chosen extension of a character `c` of `Z_N(G)`
trivial on `Z_N(G) ∩ H` to a character of `G` trivial on `H`. -/
def centralTwistCharacter (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    (c : (N ⊓ center G : Subgroup G) →* ℂˣ)
    (hc : ∀ z : (N ⊓ center G : Subgroup G), (z : G) ∈ H → c z = 1) : G →* ℂˣ :=
  (exists_extend_inf_center hH c hc).choose

theorem centralTwistCharacter_apply (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    (c : (N ⊓ center G : Subgroup G) →* ℂˣ)
    (hc : ∀ z : (N ⊓ center G : Subgroup G), (z : G) ∈ H → c z = 1)
    (z : (N ⊓ center G : Subgroup G)) : centralTwistCharacter hH c hc z = c z :=
  (exists_extend_inf_center hH c hc).choose_spec.1 z

theorem centralTwistCharacter_eq_one (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    (c : (N ⊓ center G : Subgroup G) →* ℂˣ)
    (hc : ∀ z : (N ⊓ center G : Subgroup G), (z : G) ∈ H → c z = 1) :
    ∀ x ∈ H, centralTwistCharacter hH c hc x = 1 :=
  (exists_extend_inf_center hH c hc).choose_spec.2

include hθ hAc in
/-- Kaplan–Lapid–Zou, Remark 3.11: if every commutator of `G` lies in `H`, the twist of `π` by any
character `ω` of `G` trivial on `H` that extends the character `c` of `Z_N(G)` is isomorphic to
the twist by the chosen extension `centralTwistCharacter hH c hc`. -/
def twistEquivCentralTwist (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    (c : (N ⊓ center G : Subgroup G) →* ℂˣ)
    (hc : ∀ z : (N ⊓ center G : Subgroup G), (z : G) ∈ H → c z = 1) {ω : G →* ℂˣ}
    (hωH : ∀ x ∈ H, ω x = 1) (hωc : ∀ z : (N ⊓ center G : Subgroup G), ω z = c z)
    (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    (twist ω π).Equiv (twist (centralTwistCharacter hH c hc) π) :=
  twistEquivTwistOfEqOnInfCenter h hLN hLag θ hAL hθ hAc hωH
    (centralTwistCharacter_eq_one hH c hc)
    (fun z hz => by rw [hωc ⟨z, hz⟩, centralTwistCharacter_apply hH c hc ⟨z, hz⟩]) π hπ

include h hLN hθ hAc in
/-- Kaplan–Lapid–Zou, Remark 3.11, on objects: if every commutator of `G` lies in `H`, the twists
of `π` by the characters `ω` of `G` trivial on `H` are, up to isomorphism, exactly its twists by
`centralTwistCharacter hH c hc` for the characters `c` of `Z_N(G)` trivial on `Z_N(G) ∩ H`. -/
theorem twist_orbit_eq_centralTwist_orbit (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    (∀ ω : G →* ℂˣ, (∀ x ∈ H, ω x = 1) →
      ∃ (c : (N ⊓ center G : Subgroup G) →* ℂˣ)
        (hc : ∀ z : (N ⊓ center G : Subgroup G), (z : G) ∈ H → c z = 1),
        Nonempty ((twist ω π).Equiv (twist (centralTwistCharacter hH c hc) π))) ∧
    ∀ (c : (N ⊓ center G : Subgroup G) →* ℂˣ)
      (hc : ∀ z : (N ⊓ center G : Subgroup G), (z : G) ∈ H → c z = 1),
      ∃ ω : G →* ℂˣ, (∀ x ∈ H, ω x = 1) ∧
        Nonempty ((twist (centralTwistCharacter hH c hc) π).Equiv (twist ω π)) :=
  ⟨fun ω hωH => ⟨ω.comp (N ⊓ center G).subtype, fun z hz => hωH z hz,
      ⟨twistEquivCentralTwist h hLN hLag θ hAL hθ hAc hH _ _ hωH (fun _ => rfl) π hπ⟩⟩,
    fun c hc => ⟨centralTwistCharacter hH c hc, centralTwistCharacter_eq_one hH c hc,
      ⟨Representation.Equiv.refl _⟩⟩⟩

end Langlands.KazhdanPatterson
