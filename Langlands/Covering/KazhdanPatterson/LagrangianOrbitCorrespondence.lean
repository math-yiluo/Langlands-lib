import Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries
import Langlands.Covering.KazhdanPatterson.SpecialPairDuality
import Langlands.Representation.Induction.InnerLeviTransport
import Langlands.Covering.KazhdanPatterson.LagrangianInductionTwistOrbit
import Langlands.Covering.KazhdanPatterson.WellMatchedTransferProperties

/-! # Conjugation orbits of Lagrangian restrictions and the orbit correspondence

Kaplan–Lapid–Zou, Proposition 3.10 (5), second statement, and Proposition 3.10 (8), on objects.
Let `A`, `H`, `N` be subgroups of a group `G` forming a special pair (`IsSpecialPair A H N`; `A`
plays the role of the kernel of the covering) and `L ≤ N` a Lagrangian subgroup of `N`, with `L`
and `H` normal in `G`.

* For `g ∈ G` and a character `θ` of `L`, the Lagrangian restriction `π^(θ')|_H` of a
  representation `π` of `G` along `θ' : y ↦ θ (g⁻¹ y g)` is isomorphic to the conjugate
  `x ↦ π^(θ)|_H (g⁻¹ x g)`. (In the notation of Kaplan–Lapid–Zou, where `τ^g (x) = τ (g x g⁻¹)`,
  these are `θ^(g⁻¹)` and `(π^(θ)|_H)^(g⁻¹)`.) If `A ≤ L` is central and `θ` is injective on `A`, the Lagrangian
  restrictions of `π` along the characters of `L` that agree with `θ` on `L ∩ Z(G)` are, up to
  isomorphism, exactly the conjugates of `π^(θ)|_H` by the elements of `G`; conjugation by an
  element of `NH` does not change the isomorphism class of a representation of `H`.
* For representations `τ₁`, `τ₂` of `H`, locally-`θ₁` and locally-`θ₂` on `L ∩ H`, with `τ₂`
  on a nonzero space: if `A ≤ L` is central, finite and cyclic and `θ₁`, `θ₂` are injective on
  `A`, and `Ind_{LH}^G τ₂[θ₂]` is isomorphic to a twist of `Ind_{LH}^G τ₁[θ₁]` by a character of
  `G` trivial on `H`, then `τ₂` is isomorphic to a conjugate of `τ₁` by an element of `G`; if
  every commutator of `G` lies in `H` (`G / H` is abelian), the converse holds. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uV uW

section Restriction

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) [L.Normal] [H.Normal]
  (θ : L →* ℂˣ) {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- For `L` and `H` normal in `G`, `g ∈ G` and `θ' : y ↦ θ (g⁻¹ y g)`, the operator
`π g⁻¹` is an isomorphism from the Lagrangian restriction `π^(θ')|_H` to the conjugate
`x ↦ π^(θ)|_H (g⁻¹ x g)` of `π^(θ)|_H`. -/
def lagrangianRestrictionConjugateEquiv (θ' : L →* ℂˣ) (g : G)
    (hθ' : conjCharacter θ g⁻¹ = θ') (π : Representation ℂ G V) :
    (lagrangianRestriction h hLN hLag θ' π).Equiv
      ((lagrangianRestriction h hLN hLag θ π).comp (MulAut.conjNormal g⁻¹).toMonoidHom) :=
  Representation.Equiv.mk (characterPartConjEquiv π θ θ' g hθ').symm fun x => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change π g⁻¹ (π (x : G) v) =
      π ((MulAut.conjNormal g⁻¹ x : H) : G) (π g⁻¹ v)
    rw [MulAut.conjNormal_apply, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply,
      ← map_mul, inv_inv, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]

omit [L.Normal] in
include h in
/-- For `g ∈ NH` and a representation `τ` of `H`, the conjugate `x ↦ τ (g⁻¹ x g)` is isomorphic
to `τ`: write `g = n k` with `n ∈ N`, which commutes with `H`, and `k ∈ H`. -/
theorem IsSpecialPair.nonempty_conj_equiv_of_mem_sup (τ : Representation ℂ H V) {g : G}
    (hg : g ∈ N ⊔ H) :
    Nonempty (Representation.Equiv (τ.comp (MulAut.conjNormal g⁻¹).toMonoidHom) τ) := by
  obtain ⟨n, hn, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  have e : τ.comp (MulAut.conjNormal (n * k)⁻¹).toMonoidHom =
      τ.comp (MulAut.conj (⟨k, hk⟩ : H)).symm.toMonoidHom := by
    congr 1
    refine MonoidHom.ext fun x => Subtype.ext ?_
    have hxn : n⁻¹ * (x : G) * n = x := by
      rw [mul_assoc, h.le_centralizer hn x x.2, inv_mul_cancel_left]
    have hc : (n * k)⁻¹ * (x : G) * (n * k) = k⁻¹ * x * k := by
      rw [show (n * k)⁻¹ * (x : G) * (n * k) = k⁻¹ * (n⁻¹ * x * n) * k by group, hxn]
    simpa [MulAut.conjNormal_apply, MulAut.conj_symm_apply, mul_assoc] using hc
  exact ⟨(equivOfRepresentationEq e).trans (innerPullbackEquiv τ ⟨k, hk⟩)⟩

variable (hAL : A ≤ L) (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))
  (hAc : A ≤ center G)

include hθ hAc in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (5), second statement: for `A ≤ L` central and `θ`
injective on `A`, the Lagrangian restriction `π^(θ')|_H` along a character `θ'` of `L` that
agrees with `θ` on `L ∩ Z(G)` is isomorphic to a conjugate `x ↦ π^(θ)|_H (g⁻¹ x g)`, `g ∈ G`. -/
theorem exists_lagrangianRestriction_equiv_conj (θ' : L →* ℂˣ)
    (hθ' : ∀ n : L, (n : G) ∈ center G → θ' n = θ n) (π : Representation ℂ G V) :
    ∃ g : G, Nonempty ((lagrangianRestriction h hLN hLag θ' π).Equiv
      ((lagrangianRestriction h hLN hLag θ π).comp (MulAut.conjNormal g⁻¹).toMonoidHom)) := by
  obtain ⟨g, hg⟩ := (h.exists_conjCharacter_eq_iff hAc hLN hAL θ hθ θ').mpr hθ'
  exact ⟨g⁻¹, ⟨lagrangianRestrictionConjugateEquiv h hLN hLag θ θ' g⁻¹ (by rw [inv_inv]; exact hg)
    π⟩⟩

include hθ hAc in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (5), second statement, on objects: for `A ≤ L` central
and `θ` injective on `A`, the isomorphism classes of the Lagrangian restrictions `π^(θ')|_H`, for
the characters `θ'` of `L` that agree with `θ` on `L ∩ Z(G)`, are those of the conjugates
`x ↦ π^(θ)|_H (g⁻¹ x g)` for `g ∈ G`. -/
theorem lagrangianRestriction_conj_orbit (π : Representation ℂ G V) :
    (∀ θ' : L →* ℂˣ, (∀ n : L, (n : G) ∈ center G → θ' n = θ n) →
      ∃ g : G, Nonempty ((lagrangianRestriction h hLN hLag θ' π).Equiv
        ((lagrangianRestriction h hLN hLag θ π).comp (MulAut.conjNormal g⁻¹).toMonoidHom))) ∧
    ∀ g : G, ∃ θ' : L →* ℂˣ, (∀ n : L, (n : G) ∈ center G → θ' n = θ n) ∧
      Nonempty (Representation.Equiv ((lagrangianRestriction h hLN hLag θ π).comp
        (MulAut.conjNormal g⁻¹).toMonoidHom) (lagrangianRestriction h hLN hLag θ' π)) :=
  ⟨fun θ' hθ' => exists_lagrangianRestriction_equiv_conj h hLN hLag θ hAL hθ hAc θ' hθ' π,
    fun g => ⟨conjCharacter θ g⁻¹,
      (h.exists_conjCharacter_eq_iff hAc hLN hAL θ hθ _).mp ⟨g⁻¹, rfl⟩,
      ⟨(lagrangianRestrictionConjugateEquiv h hLN hLag θ _ g rfl π).symm⟩⟩⟩

end Restriction

section LocalCharacters

variable {K : Type*} [Group K] {Y : Type*} [Group Y] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W] {j : Y →* K}

/-- Local `χ`-ness along `j` passes to isomorphic representations. -/
theorem IsLocallyCharacter.of_equiv {π : Representation ℂ K V} {π' : Representation ℂ K W}
    {χ : Y →* ℂˣ} (hπ : IsLocallyCharacter π j χ) (e : π.Equiv π') :
    IsLocallyCharacter π' j χ := by
  rw [isLocallyCharacter_iff_characterPart_eq_top] at hπ ⊢
  rw [← map_characterPart_eq j χ e, hπ, Submodule.map_top, LinearEquiv.range]

/-- A representation on a nonzero space that is locally-`χ` and locally-`χ'` along `j` has
`χ = χ'`. -/
theorem IsLocallyCharacter.eq [Nontrivial V] {π : Representation ℂ K V} {χ χ' : Y →* ℂˣ}
    (h₁ : IsLocallyCharacter π j χ) (h₂ : IsLocallyCharacter π j χ') : χ = χ' := by
  by_contra hne
  have hd := disjoint_characterPart π j hne
  rw [(isLocallyCharacter_iff_characterPart_eq_top π j χ).mp h₁,
    (isLocallyCharacter_iff_characterPart_eq_top π j χ').mp h₂, disjoint_self] at hd
  exact top_ne_bot hd

/-- If a submodule `p` of `X` is linearly isomorphic to a nonzero space, `X` is nonzero. -/
theorem nontrivial_of_submodule_linearEquiv {X : Type*} [AddCommGroup X] [Module ℂ X]
    {p : Submodule ℂ X} [Nontrivial W] (e : p ≃ₗ[ℂ] W) : Nontrivial X := by
  have := e.surjective.nontrivial
  exact p.injective_subtype.nontrivial

end LocalCharacters

section Correspondence

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) [L.Normal] [H.Normal]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

omit [L.Normal] [H.Normal] in
include h hLN hLag in
/-- Local `θ`-ness on `L ∩ H` passes to isomorphic representations of `H`. -/
theorem IsSpecialPair.locallyCharacterCompatible_of_equiv {θ : L →* ℂˣ}
    {τ : Representation ℂ H V} {τ' : Representation ℂ H W}
    (hτ : LocallyCharacterCompatible L H θ τ) (e : τ.Equiv τ') :
    LocallyCharacterCompatible L H θ τ' :=
  (h.locallyCharacterCompatible_iff hLN hLag θ τ').mpr
    (((h.locallyCharacterCompatible_iff hLN hLag θ τ).mp hτ).of_equiv e)

omit [L.Normal] [H.Normal] in
include h hLN hLag in
/-- If a representation of `H` on a nonzero space is locally-`θ` and locally-`θ'` on `L ∩ H`,
then `θ` and `θ'` agree on `L ∩ H`. -/
theorem IsSpecialPair.eqOn_inf_of_locallyCharacterCompatible [Nontrivial V] {θ θ' : L →* ℂˣ}
    {τ : Representation ℂ H V} (hτ : LocallyCharacterCompatible L H θ τ)
    (hτ' : LocallyCharacterCompatible L H θ' τ) : ∀ z : L, (z : G) ∈ H → θ' z = θ z := by
  have e := ((h.locallyCharacterCompatible_iff hLN hLag θ τ).mp hτ).eq
    ((h.locallyCharacterCompatible_iff hLN hLag θ' τ).mp hτ')
  intro z hz
  exact (DFunLike.congr_fun e ⟨z, hz, hLN z.2⟩).symm

/-- Kaplan–Lapid–Zou, Proposition 3.10 (8), the map on orbits is well defined: if every
commutator of `G` lies in `H` and `τ₂` (on a nonzero space) is isomorphic to the conjugate
`x ↦ τ₁ (g⁻¹ x g)` of `τ₁`, then `Ind_{LH}^G τ₂[θ₂]` is isomorphic to a twist of
`Ind_{LH}^G τ₁[θ₁]` by a character of `G` trivial on `H`. -/
theorem exists_lagrangianInduction_equiv_twist_of_equiv_conj
    (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H) [Nontrivial W] {θ₁ θ₂ : L →* ℂˣ}
    (τ₁ : Representation ℂ H V) (hτ₁ : LocallyCharacterCompatible L H θ₁ τ₁)
    (τ₂ : Representation ℂ H W) (hτ₂ : LocallyCharacterCompatible L H θ₂ τ₂) (g : G)
    (e : Representation.Equiv τ₂ (τ₁.comp (MulAut.conjNormal g⁻¹).toMonoidHom)) :
    ∃ ω : G →* ℂˣ, (∀ x ∈ H, ω x = 1) ∧
      Nonempty ((lagrangianInduction h hLN hLag θ₂ τ₂ hτ₂).Equiv
        (twist ω (lagrangianInduction h hLN hLag θ₁ τ₁ hτ₁))) := by
  have hc := hτ₁.conj θ₁ g
  have hagree : ∀ z : L, (z : G) ∈ H → θ₂ z = conjCharacter θ₁ g⁻¹ z :=
    h.eqOn_inf_of_locallyCharacterCompatible hLN hLag
      (h.locallyCharacterCompatible_of_equiv hLN hLag hc e.symm) hτ₂
  refine ⟨twistCharacterOfEqOnInf (conjCharacter θ₁ g⁻¹) hH hagree,
    twistCharacterOfEqOnInf_eq_one (conjCharacter θ₁ g⁻¹) hH hagree, ⟨?_⟩⟩
  exact (lagrangianInductionEquivOfEquiv h hLN hLag θ₂ hτ₂ (hc.congr hagree) e).trans
    ((lagrangianInductionEquivTwistOfEqOnInf h hLN hLag (conjCharacter θ₁ g⁻¹) hH hagree _
      hc).trans (twistEquiv _ (lagrangianInductionConjEquiv h hLN hLag θ₁ g τ₁ hτ₁)))

variable (hAL : A ≤ L) (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include hAc in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (8), the map on orbits is injective: for `A ≤ L` central,
finite and cyclic and `θ₁`, `θ₂` injective on `A`, if `Ind_{LH}^G τ₂[θ₂]` (with `τ₂` on a
nonzero space) is isomorphic to the twist of `Ind_{LH}^G τ₁[θ₁]` by a character `ω` of `G`
trivial on `H`, then `τ₂` is isomorphic to a conjugate `x ↦ τ₁ (g⁻¹ x g)`, `g ∈ G`. -/
theorem exists_equiv_conj_of_lagrangianInduction_equiv_twist [Nontrivial W] {θ₁ θ₂ : L →* ℂˣ}
    (hθ₁ : Function.Injective (θ₁.comp (Subgroup.inclusion hAL)))
    (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL)))
    (τ₁ : Representation ℂ H V) (hτ₁ : LocallyCharacterCompatible L H θ₁ τ₁)
    (τ₂ : Representation ℂ H W) (hτ₂ : LocallyCharacterCompatible L H θ₂ τ₂)
    (ω : G →* ℂˣ) (hωH : ∀ x ∈ H, ω x = 1)
    (E : (lagrangianInduction h hLN hLag θ₂ τ₂ hτ₂).Equiv
      (twist ω (lagrangianInduction h hLN hLag θ₁ τ₁ hτ₁))) :
    ∃ g : G, Nonempty (Representation.Equiv τ₂ (τ₁.comp (MulAut.conjNormal g⁻¹).toMonoidHom)) := by
  have hτ₃ : LocallyCharacterCompatible L H (θ₁ * ω.comp L.subtype) τ₁ :=
    hτ₁.congr (mul_comp_subtype_eqOn_inf θ₁ ω hωH)
  have hθ₃ : Function.Injective ((θ₁ * ω.comp L.subtype).comp (Subgroup.inclusion hAL)) := by
    have e : (θ₁ * ω.comp L.subtype).comp (Subgroup.inclusion hAL) =
        θ₁.comp (Subgroup.inclusion hAL) := MonoidHom.ext fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype, Subgroup.coe_inclusion, hωH _ (h.le_left a.2), mul_one]
    rw [e]
    exact hθ₁
  have F := E.trans (twistLagrangianInductionEquivOfTrivialOn h hLN hLag θ₁ ω hωH τ₁ hτ₁)
  have R₂ := lagrangianRestrictionInductionEquiv h hLN hLag θ₂ hAL hθ₂ τ₂ hτ₂
  have : Nontrivial _ := nontrivial_of_submodule_linearEquiv R₂.toLinearEquiv
  have hχ := (isLocallyCharacter_lagrangianInduction h hLN hLag θ₂ hAL hθ₂ hAc τ₂ hτ₂).eq
    ((isLocallyCharacter_lagrangianInduction h hLN hLag _ hAL hθ₃ hAc τ₁ hτ₃).of_equiv F.symm)
  have hagree : ∀ n : L, (n : G) ∈ center G → θ₂ n = (θ₁ * ω.comp L.subtype) n :=
    fun n hn => DFunLike.congr_fun hχ ⟨n, hLN n.2, hn⟩
  obtain ⟨g, ⟨e⟩⟩ := exists_lagrangianRestriction_equiv_conj h hLN hLag _ hAL hθ₃ hAc θ₂ hagree
    (lagrangianInduction h hLN hLag _ τ₁ hτ₃)
  exact ⟨g, ⟨R₂.symm.trans ((lagrangianRestrictionEquivOfEquiv h hLN hLag θ₂ F).trans
    (e.trans (equivCompOfEq
      (lagrangianRestrictionInductionEquiv h hLN hLag (θ₁ * ω.comp L.subtype) hAL hθ₃ τ₁ hτ₃)
      (MulAut.conjNormal g⁻¹).toMonoidHom _ fun _ => rfl)))⟩⟩

include hAc in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (8), on objects: if every commutator of `G` lies in `H`,
`A ≤ L` is central, finite and cyclic, `θ₁`, `θ₂` are injective on `A` and `τ₂` is on a nonzero
space, then `Ind_{LH}^G τ₂[θ₂]` is isomorphic to a twist of `Ind_{LH}^G τ₁[θ₁]` by a character
of `G` trivial on `H` exactly when `τ₂` is isomorphic to a conjugate `x ↦ τ₁ (g⁻¹ x g)` of `τ₁`,
`g ∈ G`. -/
theorem lagrangianInduction_twist_equiv_iff_conj (hH : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ H)
    [Nontrivial W] {θ₁ θ₂ : L →* ℂˣ}
    (hθ₁ : Function.Injective (θ₁.comp (Subgroup.inclusion hAL)))
    (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL)))
    (τ₁ : Representation ℂ H V) (hτ₁ : LocallyCharacterCompatible L H θ₁ τ₁)
    (τ₂ : Representation ℂ H W) (hτ₂ : LocallyCharacterCompatible L H θ₂ τ₂) :
    (∃ ω : G →* ℂˣ, (∀ x ∈ H, ω x = 1) ∧
      Nonempty ((lagrangianInduction h hLN hLag θ₂ τ₂ hτ₂).Equiv
        (twist ω (lagrangianInduction h hLN hLag θ₁ τ₁ hτ₁)))) ↔
    ∃ g : G, Nonempty (Representation.Equiv τ₂ (τ₁.comp (MulAut.conjNormal g⁻¹).toMonoidHom)) :=
  ⟨fun ⟨ω, hωH, ⟨E⟩⟩ => exists_equiv_conj_of_lagrangianInduction_equiv_twist h hLN hLag hAL hAc
      hθ₁ hθ₂ τ₁ hτ₁ τ₂ hτ₂ ω hωH E,
    fun ⟨g, ⟨e⟩⟩ => exists_lagrangianInduction_equiv_twist_of_equiv_conj h hLN hLag hH τ₁ hτ₁ τ₂
      hτ₂ g e⟩

end Correspondence

end Langlands.KazhdanPatterson
