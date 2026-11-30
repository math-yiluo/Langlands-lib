import Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries

/-! # Compatibility of Lagrangian induction for nested special pairs

Kaplan–Lapid–Zou, Lemma 3.14 (1)–(4). Let `(H, N₁)` and `(H, N₂)` be special pairs with kernel
`A` in a group `G`, with the same `H` and with `N₂ ≤ N₁`.

* Part (1): `N₁ H = N₂ H` and `N₁ = (N₁ ∩ H) N₂`.
* Parts (2) and (3), for `A` central, finite and cyclic: `Z_{N₁}(G) = Z_{N₂}(G) Z_{N₁ ∩ H}(G)`
  and `Z(N₁) = Z_{N₂}(G) (N₁ ∩ H) = Z_{N₁}(G) (N₂ ∩ H)`.
* Part (4), on objects: for Lagrangian subgroups `L₂ ≤ L₁` of `N₂` and `N₁`, a character `θ₁`
  of `L₁` with restriction `θ₂` to `L₂`, and a representation `τ` of `H` that is locally-`θ₁` on
  `L₁ ∩ H`, the representation `τ` is locally-`θ₂` on `L₂ ∩ H`, `L₁ H = L₂ H`, the extensions
  `τ[θ₁]` and `τ[θ₂]` agree on this group, and the Lagrangian inductions are isomorphic. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uV

section Nested

variable {G : Type uG} [Group G] {A H N₁ N₂ : Subgroup G}
  (h₁ : IsSpecialPair A H N₁) (h₂ : IsSpecialPair A H N₂) (hN : N₂ ≤ N₁)

include h₁ h₂ in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.14: `N₁ ≤ Z_G(H ∩ N₂) = N₂ H`, since `N₁` centralizes
`H`. -/
theorem IsSpecialPair.le_sup_of_isSpecialPair : N₁ ≤ N₂ ⊔ H := by
  rw [← h₂.centralizer_inf]
  exact h₁.le_centralizer.trans (Subgroup.centralizer_le fun _ hx => (Subgroup.mem_inf.mp hx).1)

include h₁ h₂ hN in
/-- Kaplan–Lapid–Zou, Lemma 3.14 (1): `N₁ H = N₂ H`. -/
theorem IsSpecialPair.sup_eq_sup_of_le : N₁ ⊔ H = N₂ ⊔ H :=
  le_antisymm (sup_le (h₁.le_sup_of_isSpecialPair h₂) le_sup_right) (sup_le_sup_right hN H)

include h₁ h₂ hN in
/-- Kaplan–Lapid–Zou, Lemma 3.14 (1): `N₁ = (N₁ ∩ H) N₂`. -/
theorem IsSpecialPair.eq_inf_sup_of_le : N₁ = (H ⊓ N₁) ⊔ N₂ := by
  have := h₂.normal
  refine le_antisymm (fun x hx => ?_) (sup_le inf_le_right hN)
  obtain ⟨n, hn, y, hy, rfl⟩ :=
    Subgroup.mem_sup_of_normal_right.mp (h₁.le_sup_of_isSpecialPair h₂ hx)
  have hyN : y ∈ N₁ := by
    have := N₁.mul_mem (N₁.inv_mem (hN hn)) hx
    rwa [inv_mul_cancel_left] at this
  rw [sup_comm]
  exact Subgroup.mul_mem_sup hn ⟨hy, hyN⟩

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include h₂ hN hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.14 (3): `Z_{N₁}(G) = Z_{N₂}(G) Z_{N₁ ∩ H}(G)`, from
`Z(G) = Z_{N₂}(G) Z_H(G)` ((3.9h) for `(H, N₂)`). -/
theorem IsSpecialPair.inf_center_eq_sup_of_le :
    N₁ ⊓ center G = (N₂ ⊓ center G) ⊔ (H ⊓ N₁ ⊓ center G) := by
  refine le_antisymm (fun z hz => ?_)
    (sup_le (inf_le_inf_right _ hN) (inf_le_inf_right _ inf_le_right))
  have hz' : z ∈ (N₂ ⊓ center G) ⊔ (H ⊓ center G) := by
    rw [← h₂.center_eq_sup hAc]
    exact hz.2
  have := h₂.normal
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hz'
  have hbN : b ∈ N₁ := by
    have := N₁.mul_mem (N₁.inv_mem (hN ha.1)) hz.1
    rwa [inv_mul_cancel_left] at this
  exact Subgroup.mul_mem_sup ha ⟨⟨hb.1, hbN⟩, hb.2⟩

include h₁ h₂ hN hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.14 (2), first equality: `Z(N₁) = Z_{N₂}(G) (N₁ ∩ H)`. -/
theorem IsSpecialPair.center_eq_sup_inf_of_le :
    (center N₁).map N₁.subtype = (N₂ ⊓ center G) ⊔ (H ⊓ N₁) := by
  rw [h₁.center_eq hAc, h₂.inf_center_eq_sup_of_le hN hAc, sup_assoc,
    sup_eq_right.mpr (inf_le_left : H ⊓ N₁ ⊓ center G ≤ H ⊓ N₁)]

include h₁ h₂ hN hAc in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.14: `Z(N₂) ≤ Z(N₁)`. -/
theorem IsSpecialPair.map_center_le_of_le :
    (center N₂).map N₂.subtype ≤ (center N₁).map N₁.subtype := by
  rw [h₂.center_eq hAc, h₁.center_eq_sup_inf_of_le h₂ hN hAc]
  exact sup_le_sup_left (inf_le_inf_left H hN) _

include h₁ h₂ hN hAc in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.14: by (3.9e) for both pairs and `N₁ H = N₂ H`,
`[N₁ ∩ H : Z_{N₁ ∩ H}(G)] = [N₂ ∩ H : Z_{N₂ ∩ H}(G)]`. -/
theorem IsSpecialPair.relIndex_inf_eq_of_le :
    (center G).relIndex (H ⊓ N₁) = (center G).relIndex (H ⊓ N₂) := by
  rw [← (h₁.index_sup_eq hAc).2, ← (h₂.index_sup_eq hAc).2, h₁.sup_eq_sup_of_le h₂ hN]

include h₁ h₂ hN hAc in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.14: `N₁ ∩ H ≤ (N₂ ∩ H) Z_{N₁}(G)`. -/
theorem IsSpecialPair.inf_le_sup_of_le : H ⊓ N₁ ≤ (H ⊓ N₂) ⊔ (N₁ ⊓ center G) := by
  have hne : (center G).relIndex (H ⊓ N₂) ≠ 0 := by
    rw [← h₁.relIndex_inf_eq_of_le h₂ hN hAc, ← (h₁.index_sup_eq hAc).2]
    exact ne_zero_of_dvd_ne_zero h₁.index_ne_zero (Subgroup.index_dvd_of_le le_sup_right)
  have hmul := Subgroup.relIndex_mul_relIndex (center G) ((H ⊓ N₂) ⊔ center G)
    ((H ⊓ N₁) ⊔ center G) le_sup_right (sup_le_sup_right (inf_le_inf_left H hN) _)
  rw [Subgroup.relIndex_sup_right, Subgroup.relIndex_sup_right,
    h₁.relIndex_inf_eq_of_le h₂ hN hAc] at hmul
  have hS : H ⊓ N₁ ≤ (H ⊓ N₂) ⊔ center G :=
    le_sup_left.trans (Subgroup.relIndex_eq_one.mp ((mul_eq_left₀ hne).mp hmul))
  intro x hx
  obtain ⟨t, ht, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hS hx)
  have hcN : c ∈ N₁ := by
    have := N₁.mul_mem (N₁.inv_mem (hN ht.2)) hx.2
    rwa [inv_mul_cancel_left] at this
  exact Subgroup.mul_mem_sup ht ⟨hcN, hc⟩

include h₁ h₂ hN hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.14 (2), second equality: `Z(N₁) = Z_{N₁}(G) (N₂ ∩ H)`. -/
theorem IsSpecialPair.center_eq_inf_sup_of_le :
    (center N₁).map N₁.subtype = (N₁ ⊓ center G) ⊔ (H ⊓ N₂) := by
  rw [h₁.center_eq hAc]
  exact le_antisymm (sup_le le_sup_left ((h₁.inf_le_sup_of_le h₂ hN hAc).trans (sup_comm _ _).le))
    (sup_le_sup_left (inf_le_inf_left H hN) _)

end Nested

section Coinduction

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Coinduction along equal subgroups: for `K₁ = K₂`,
`Ind_{K₁}^G ρ ≅ Ind_{K₂}^G (ρ ∘ (K₂ ↪ K₁))`. -/
def coindEquivOfEq {K₁ K₂ : Subgroup G} (e : K₁ = K₂) (ρ : Representation ℂ K₁ V) :
    (ρ.coind K₁.subtype).Equiv
      (Representation.coind K₂.subtype (ρ.comp (Subgroup.inclusion e.ge))) := by
  subst e
  exact Clifford.coindEquivOfEquiv _ (equivOfRepresentationEq (MonoidHom.ext fun _ => rfl))

end Coinduction

/-- A representation of `H` that is locally-`θ₁` on `L₁ ∩ H` is locally-`θ₁|_{L₂}` on `L₂ ∩ H`
for `L₂ ≤ L₁`. -/
theorem LocallyCharacterCompatible.comp_inclusion {G : Type uG} [Group G] {L₁ L₂ H : Subgroup G}
    (hL : L₂ ≤ L₁) {θ₁ : L₁ →* ℂˣ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ H V} (hτ : LocallyCharacterCompatible L₁ H θ₁ τ) :
    LocallyCharacterCompatible L₂ H (θ₁.comp (Subgroup.inclusion hL)) τ := by
  intro v
  obtain ⟨m, hm⟩ := hτ v
  exact ⟨m, fun z hz => hm (Subgroup.inclusion hL z) hz⟩

section Lagrangian

variable {G : Type uG} [Group G] {A H N₁ N₂ : Subgroup G}
  (h₁ : IsSpecialPair A H N₁) (h₂ : IsSpecialPair A H N₂)
  {L₁ L₂ : Subgroup G} (hL₁ : L₁ ≤ N₁) (hLag₁ : IsLagrangian (L₁.subgroupOf N₁))
  (hL₂ : L₂ ≤ N₂) (hLag₂ : IsLagrangian (L₂.subgroupOf N₂)) (hL : L₂ ≤ L₁)
  (θ₁ : L₁ →* ℂˣ) {V : Type uV} [AddCommGroup V] [Module ℂ V]

include h₂ hL₁ hLag₁ hL₂ hLag₂ hL in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.14 (4): `L₁ ≤ Z_G(L₂) = L₂ H` ((3.9a)), so
`L₁ H = L₂ H`. -/
theorem IsSpecialPair.sup_eq_sup_of_isLagrangian_le : L₁ ⊔ H = L₂ ⊔ H := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right hL H)
  rw [← h₂.centralizer_eq_sup_of_isLagrangian hL₂ hLag₂]
  exact (le_centralizer_self_of_isLagrangian hL₁ hLag₁).trans
    (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hL))

include h₁ h₂ in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.14 (4): on `L₂ H = L₁ H`, `τ[θ₂] = τ[θ₁]` for the
restriction `θ₂` of `θ₁` to `L₂`. -/
theorem lagrangianExtension_eq_comp_of_le (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L₁ H θ₁ τ) :
    lagrangianExtension h₂ hL₂ hLag₂ (θ₁.comp (Subgroup.inclusion hL)) τ
        (hτ.comp_inclusion hL) =
      (lagrangianExtension h₁ hL₁ hLag₁ θ₁ τ hτ).comp
        (Subgroup.inclusion (h₂.sup_eq_sup_of_isLagrangian_le hL₁ hLag₁ hL₂ hLag₂ hL).ge) := by
  refine (eq_lagrangianExtension h₂ hL₂ hLag₂ _ τ _ _ (fun x => ?_) (fun v => ?_)).symm
  · exact lagrangianExtension_inclusion_right h₁ hL₁ hLag₁ θ₁ τ hτ x
  · obtain ⟨m, hm⟩ := isLocallyCharacter_lagrangianExtension h₁ hL₁ hLag₁ θ₁ τ hτ v
    exact ⟨m, fun y => hm (Subgroup.inclusion hL y)⟩

/-- Kaplan–Lapid–Zou, Lemma 3.14 (4), on objects: for Lagrangian subgroups `L₂ ≤ L₁` of `N₂` and
`N₁`, a character `θ₁` of `L₁` with restriction `θ₂` to `L₂` and `τ` locally-`θ₁` on `L₁ ∩ H`,
`Ind_{L₁H}^G τ[θ₁] ≅ Ind_{L₂H}^G τ[θ₂]`. -/
def lagrangianInductionEquivOfLE (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L₁ H θ₁ τ) :
    (lagrangianInduction h₁ hL₁ hLag₁ θ₁ τ hτ).Equiv
      (lagrangianInduction h₂ hL₂ hLag₂ (θ₁.comp (Subgroup.inclusion hL)) τ
        (hτ.comp_inclusion hL)) :=
  (coindEquivOfEq (h₂.sup_eq_sup_of_isLagrangian_le hL₁ hLag₁ hL₂ hLag₂ hL) _).trans
    (Clifford.coindEquivOfEquiv _ (equivOfRepresentationEq
      (lagrangianExtension_eq_comp_of_le h₁ h₂ hL₁ hLag₁ hL₂ hLag₂ hL θ₁ τ hτ).symm))

end Lagrangian

end Langlands.KazhdanPatterson
