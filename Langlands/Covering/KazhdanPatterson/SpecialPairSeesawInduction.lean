import Langlands.Covering.KazhdanPatterson.SpecialPairSeesaw
import Langlands.BushnellKutzko.CoinductionIntertwining
import Langlands.VirtualRepresentation.ExactInductionTransitivity
import Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence
import Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries
import Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction
import Langlands.Representation.Category.Twist

/-! # Lagrangian induction in stages for special pairs with `H₁ ≤ H₂` and `N₂ ≤ N₁`

Kaplan–Lapid–Zou, Lemma 3.16 (5): the identity
`LI_{H₂, N₂} LI^{H₂}_{H₁, N₁'} τ = LI_{H₁, N₁} τ` at the end of its proof, for one choice of
Lagrangian subgroups and of a character.

`G` is a group (no topology) and `A`, `H₁`, `N₁`, `H₂`, `N₂` are subgroups such that
`(H₁, N₁)` and `(H₂, N₂)` are special pairs with kernel `A` (`h₁`, `h₂`), `H₁ ≤ H₂` (`hH`) and
`N₂ ≤ N₁` (`hN`). Write `N₁' = N₁ ⊓ H₂`. `L₁'` is a Lagrangian subgroup of `N₁'` (`hL₁'`,
`hLag₁'`) and `L₂` a Lagrangian subgroup of `N₂` (`hL₂`, `hLag₂`); `L₁ = L₁' ⊔ L₂` is then a
Lagrangian subgroup of `N₁` (`IsSpecialPair.isLagrangian_sup`). `θ` is any character of `L₁`
and `τ` a complex representation of `H₁` that is locally-`θ` on `L₁ ∩ H₁` (`hτ`); `θ₁'` and
`θ₂` are the restrictions of `θ` to `L₁'` and `L₂`. Each declaration uses only the hypotheses
among these that appear in its statement or its `include` line.

The main result `lagrangianInductionSeesawEquiv` is an equivalence
`Ind_{L₁ H₁}^G τ[θ] ≃ Ind_{L₂ H₂}^G (Ind_{L₁' H₁}^{H₂} τ[θ₁'])[θ₂]` of representations of `G`,
where `Ind` is coinduction, as in the Library's `lagrangianInduction`. The inner
representation `seesawInnerInduction` is `Ind_{L₁' H₁}^{H₂} τ[θ₁']`, which the source's proof
uses as `LI^{H₂}_{H₁, N₁'} τ` for the special pair `(H₁, N₁')` in `H₂`; it is defined
directly, not as `lagrangianInduction` for the `subgroupOf` pair in `H₂`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uV

section Transport

variable {K : Type*} [Group K] {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
  [Module ℂ Y]

/-- An equivalence `e : ρ ≃ σ` of representations writes `σ g` as `e ∘ ρ g ∘ e⁻¹`. -/
theorem apply_eq_conjAlgEquiv_of_equiv {ρ : Representation ℂ K X}
    {σ : Representation ℂ K Y} (e : ρ.Equiv σ) (g : K) :
    σ g = e.toLinearEquiv.conjAlgEquiv ℂ (ρ g) := by
  refine LinearMap.ext fun v => ?_
  rw [LinearEquiv.conjAlgEquiv_apply]
  have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g
    (e.toLinearEquiv.symm v)
  simp only [Representation.Equiv.coe_toIntertwiningMap] at h
  change σ g v = e.toLinearEquiv (ρ g (e.toLinearEquiv.symm v))
  rw [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap, h]
  congr 1
  exact (e.toLinearEquiv.apply_symm_apply v).symm

/-- If `ρ` is locally-`χ` on `Z ∩ H` and `ρ ≃ σ` as representations of `H`, then `σ` is
locally-`χ` on `Z ∩ H`. -/
theorem LocallyCharacterCompatible.of_equiv {G : Type*} [Group G] {Z H : Subgroup G}
    {χ : Z →* ℂˣ} {ρ : Representation ℂ H X} {σ : Representation ℂ H Y} (e : ρ.Equiv σ)
    (hρ : LocallyCharacterCompatible Z H χ ρ) : LocallyCharacterCompatible Z H χ σ := by
  intro w
  obtain ⟨m, hm⟩ := hρ (e.toLinearEquiv.symm w)
  refine ⟨m, fun z hz => ?_⟩
  have h : σ ⟨z, hz⟩ - algebraMap ℂ (Module.End ℂ Y) (χ z) =
      e.toLinearEquiv.conjAlgEquiv ℂ (ρ ⟨z, hz⟩ - algebraMap ℂ (Module.End ℂ X) (χ z)) := by
    rw [map_sub, AlgEquiv.commutes, apply_eq_conjAlgEquiv_of_equiv e]
  rw [h, ← map_pow, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact (congrArg e.toLinearEquiv (hm z hz)).trans (map_zero _)

end Transport

section Central

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- If `L ≤ H` is central in `G` and `H` has finite index, the coinduction to `G` of a
representation of `H` that is locally-`ψ` on `L` is locally-`ψ` on `L`. -/
theorem isLocallyCharacter_coind_of_le_center (H : Subgroup G) [H.FiniteIndex] {L : Subgroup G}
    (hLH : L ≤ H) (hLc : L ≤ center G) (ψ : L →* ℂˣ) (τ : Representation ℂ H V)
    (hτ : IsLocallyCharacter τ (Subgroup.inclusion hLH) ψ) :
    IsLocallyCharacter (τ.coind H.subtype) L.subtype ψ := by
  have : L.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (hLc hn) g, mul_inv_cancel_right]
    exact hn⟩
  rw [isLocallyCharacter_iff_characterPart_eq_top, eq_top_iff]
  have hO := isLocallyCharacterOrbit_coind H hLH ψ τ hτ
  rw [IsLocallyCharacterOrbit] at hO
  rw [← hO]
  refine iSup_le fun g => (map_characterPart_le _ ψ g).trans (le_of_eq ?_)
  congr 1
  refine MonoidHom.ext fun y => ?_
  rw [conjCharacter_apply]
  congr 1
  apply Subtype.ext
  rw [MulAut.conjNormal_apply, Subgroup.mem_center_iff.mp (hLc y.2), mul_inv_cancel_right]

end Central

section Lagrangian

variable {G : Type uG} [Group G]

/-- Converse of the Library's `inf_centralizer_eq_of_isLagrangian`: if `N ∩ Z_G(L) = L`, then
`L` is a Lagrangian subgroup of `N`. -/
theorem isLagrangian_subgroupOf_of_inf_centralizer_eq {L N : Subgroup G}
    (h : N ⊓ centralizer (L : Set G) = L) : IsLagrangian (L.subgroupOf N) := by
  have hLN : L ≤ N := fun x hx => (h.ge hx).1
  show centralizer ((L.subgroupOf N : Subgroup N) : Set N) = L.subgroupOf N
  refine le_antisymm (fun x hx => ?_) (fun x hx y hy => ?_)
  · rw [mem_subgroupOf]
    refine h.le ⟨x.2, fun y hy => ?_⟩
    exact congrArg Subtype.val (hx ⟨y, hLN hy⟩ (mem_subgroupOf.mpr hy))
  · exact Subtype.ext ((h.ge (mem_subgroupOf.mp hx)).2 y (mem_subgroupOf.mp hy))

variable {A H₁ N₁ H₂ N₂ : Subgroup G} (h₁ : IsSpecialPair A H₁ N₁) (h₂ : IsSpecialPair A H₂ N₂)
  (hH : H₁ ≤ H₂) (hN : N₂ ≤ N₁) {L₁' L₂ : Subgroup G} (hL₁' : L₁' ≤ N₁ ⊓ H₂)
  (hLag₁' : IsLagrangian (L₁'.subgroupOf (N₁ ⊓ H₂))) (hL₂ : L₂ ≤ N₂)
  (hLag₂ : IsLagrangian (L₂.subgroupOf N₂))

include hN hL₁' hL₂ in
/-- If `L₁' ≤ N₁ ∩ H₂`, `L₂ ≤ N₂` and `N₂ ≤ N₁`, then `L₁ = L₁' L₂ ≤ N₁`. -/
theorem seesawLagrangian_le : L₁' ⊔ L₂ ≤ N₁ :=
  sup_le (hL₁'.trans inf_le_left) (hL₂.trans hN)

include h₂ hL₁' hLag₁' hL₂ hLag₂ in
/-- For a special pair `(H₂, N₂)`, a Lagrangian subgroup `L₁'` of `N₁ ∩ H₂` and a Lagrangian
subgroup `L₂` of `N₂`, `L₁ = L₁' L₂` is commutative: `L₁'` and `L₂` are, and `L₂ ≤ N₂`
centralizes `L₁' ≤ H₂`. -/
theorem IsSpecialPair.sup_le_centralizer_sup :
    L₁' ⊔ L₂ ≤ centralizer ((L₁' ⊔ L₂ : Subgroup G) : Set G) := by
  have hc₁ : L₁' ⊔ L₂ ≤ centralizer (L₁' : Set G) := sup_le
    (le_centralizer_self_of_isLagrangian hL₁' hLag₁')
    (fun x hx y hy => h₂.le_centralizer (hL₂ hx) y (hL₁' hy).2)
  have hc₂ : L₁' ⊔ L₂ ≤ centralizer (L₂ : Set G) := sup_le
    (fun x hx y hy => (h₂.le_centralizer (hL₂ hy) x (hL₁' hx).2).symm)
    (le_centralizer_self_of_isLagrangian hL₂ hLag₂)
  exact fun x hx => mem_centralizer_sup (hc₁ hx) (hc₂ hx)

include h₂ hN hL₁' hLag₁' hL₂ hLag₂ in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (5): for a special pair `(H₂, N₂)` with `N₂ ≤ N₁`, a
Lagrangian subgroup `L₁'` of `N₁' = N₁ ∩ H₂` and a Lagrangian subgroup `L₂` of `N₂`,
`L₁ = L₁' L₂` is a Lagrangian subgroup of `N₁`. (The proof here is direct; the source uses that
`N₁' N₂` is coisotropic in `N₁`.) -/
theorem IsSpecialPair.isLagrangian_sup : IsLagrangian ((L₁' ⊔ L₂).subgroupOf N₁) := by
  refine isLagrangian_subgroupOf_of_inf_centralizer_eq (le_antisymm (fun x hx => ?_)
    (le_inf (seesawLagrangian_le hN hL₁' hL₂) (h₂.sup_le_centralizer_sup hL₁' hLag₁' hL₂ hLag₂)))
  obtain ⟨hxN, hxc⟩ := hx
  have := normal_of_commutator_mem_le h₂.commutator_mem h₂.le_right
  have hx' : x ∈ H₂ ⊔ N₂ := by
    rw [sup_comm, ← h₂.centralizer_inf]
    exact Subgroup.centralizer_le ((h₂.inf_le_of_isLagrangian hLag₂).trans le_sup_right) hxc
  obtain ⟨y, hy, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
  have hyN : y ∈ N₁ := by
    have := N₁.mul_mem hxN (N₁.inv_mem (hN hn))
    rwa [mul_inv_cancel_right] at this
  have hyL : y ∈ L₁' := by
    rw [← inf_centralizer_eq_of_isLagrangian hL₁' hLag₁']
    refine ⟨⟨hyN, hy⟩, fun z hz => ?_⟩
    have hzx : z * (y * n) = y * n * z := hxc z (Subgroup.mem_sup_left hz)
    have hzn : z * n = n * z := h₂.le_centralizer hn z (hL₁' hz).2
    have h' : z * y * n = y * z * n := by
      rw [mul_assoc, hzx, mul_assoc, ← hzn, ← mul_assoc]
    exact mul_right_cancel h'
  have hnL : n ∈ L₂ := by
    rw [← inf_centralizer_eq_of_isLagrangian hL₂ hLag₂]
    refine ⟨hn, fun z hz => ?_⟩
    have hzx : z * (y * n) = y * n * z := hxc z (Subgroup.mem_sup_right hz)
    have hzy : y * z = z * y := h₂.le_centralizer (hL₂ hz) y hy
    have h' : y * (z * n) = y * (n * z) := by
      rw [← mul_assoc, hzy, mul_assoc, hzx, mul_assoc]
    exact mul_left_cancel h'
  exact Subgroup.mul_mem_sup hyL hnL

include h₂ hN hL₁' hLag₁' hL₂ hLag₂ in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (5): under the hypotheses of
`IsSpecialPair.isLagrangian_sup`, `L₁ ∩ H₂ ≤ L₁'` (so that `L₁ ∩ H₂ = L₁'`). -/
theorem IsSpecialPair.sup_inf_le_left : (L₁' ⊔ L₂) ⊓ H₂ ≤ L₁' := fun x hx => by
  rw [← inf_centralizer_eq_of_isLagrangian hL₁' hLag₁']
  exact ⟨⟨seesawLagrangian_le hN hL₁' hL₂ hx.1, hx.2⟩,
    fun z hz => h₂.sup_le_centralizer_sup hL₁' hLag₁' hL₂ hLag₂ hx.1 z (Subgroup.mem_sup_left hz)⟩

end Lagrangian

section Induction

variable {G : Type uG} [Group G] {A H₁ N₁ H₂ N₂ : Subgroup G} (h₁ : IsSpecialPair A H₁ N₁)
  (h₂ : IsSpecialPair A H₂ N₂) (hH : H₁ ≤ H₂) (hN : N₂ ≤ N₁) {L₁' L₂ : Subgroup G}
  (hL₁' : L₁' ≤ N₁ ⊓ H₂) (hLag₁' : IsLagrangian (L₁'.subgroupOf (N₁ ⊓ H₂))) (hL₂ : L₂ ≤ N₂)
  (hLag₂ : IsLagrangian (L₂.subgroupOf N₂)) (θ : (L₁' ⊔ L₂ : Subgroup G) →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ H₁ V)
  (hτ : LocallyCharacterCompatible (L₁' ⊔ L₂) H₁ θ τ)

include hH hL₁' in
/-- If `H₁ ≤ H₂` and `L₁' ≤ N₁ ∩ H₂`, then `L₁' H₁ ≤ H₂`. -/
theorem seesawInner_le : L₁' ⊔ H₁ ≤ H₂ :=
  sup_le (hL₁'.trans inf_le_right) hH

include hH hL₁' in
/-- If `H₁ ≤ H₂` and `L₁' ≤ N₁ ∩ H₂`, then `L₁ H₁ ≤ L₂ H₂` for `L₁ = L₁' L₂`. -/
theorem seesawOuter_le : L₁' ⊔ L₂ ⊔ H₁ ≤ L₂ ⊔ H₂ :=
  sup_le (sup_le ((hL₁'.trans inf_le_right).trans le_sup_right) le_sup_left) (hH.trans le_sup_right)

/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (5): for a special pair `(H₁, N₁)`, a Lagrangian
subgroup `L₁'` of `N₁ ∩ H₂` and a representation `τ` of `H₁` that is locally-`θ` on `L₁ ∩ H₁`,
the extension `τ[θ₁']` of `τ` from `H₁` to `L₁' H₁` that is locally-`θ₁'` on `L₁'`, where `θ₁'`
is the restriction of `θ` to `L₁'` (the Library's `locallyCharacterExtension`, with exponent
`[G : H₁]`). -/
def seesawInnerExtension : Representation ℂ (L₁' ⊔ H₁ : Subgroup G) V :=
  locallyCharacterExtension L₁' H₁ ((hL₁'.trans inf_le_left).trans h₁.le_centralizer)
    (le_centralizer_self_of_isLagrangian hL₁' hLag₁') h₁.index_ne_zero
    (fun z => h₁.pow_index_mem z) (θ.comp (Subgroup.inclusion le_sup_left)) τ
    (hτ.comp_inclusion le_sup_left)

/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (5): under the hypotheses of `seesawInnerExtension`
and `H₁ ≤ H₂`, the representation `Ind_{L₁' H₁}^{H₂} τ[θ₁']` of `H₂` (coinduction), which the
source uses as the Lagrangian induction `LI^{H₂}_{H₁, N₁'} τ` for the special pair `(H₁, N₁')`
in `H₂`. It is not stated here as `lagrangianInduction` for the `subgroupOf` pair. -/
def seesawInnerInduction :
    Representation ℂ H₂ (Representation.coindV ((L₁' ⊔ H₁).subgroupOf H₂).subtype
      (BushnellKutzko.subgroupOfRep (seesawInner_le hH hL₁')
        (seesawInnerExtension h₁ hL₁' hLag₁' θ τ hτ))) :=
  BushnellKutzko.coindOfLe (seesawInner_le hH hL₁') (seesawInnerExtension h₁ hL₁' hLag₁' θ τ hτ)

include h₂ hN hL₂ hLag₂ in
/-- For special pairs `(H₁, N₁)`, `(H₂, N₂)` with `N₂ ≤ N₁`, Lagrangian subgroups `L₁'` of
`N₁ ∩ H₂` and `L₂` of `N₂`, and `τ` locally-`θ` on `L₁ ∩ H₁`, `τ[θ₁']` is the restriction from
`L₁ H₁` to `L₁' H₁` of the Lagrangian extension `τ[θ]` for `(H₁, N₁)` and `L₁`. -/
theorem seesawInnerExtension_eq :
    seesawInnerExtension h₁ hL₁' hLag₁' θ τ hτ =
      (lagrangianExtension h₁ (seesawLagrangian_le hN hL₁' hL₂)
        (h₂.isLagrangian_sup hN hL₁' hLag₁' hL₂ hLag₂) θ τ hτ).comp
        (Subgroup.inclusion (sup_le_sup_right le_sup_left H₁)) := by
  symm
  refine eq_locallyCharacterExtension L₁' H₁ ((hL₁'.trans inf_le_left).trans h₁.le_centralizer)
    (le_centralizer_self_of_isLagrangian hL₁' hLag₁') h₁.index_ne_zero
    (fun z => h₁.pow_index_mem z) (θ.comp (Subgroup.inclusion le_sup_left)) τ
    (hτ.comp_inclusion le_sup_left) _ (fun x => ?_) (fun v => ?_)
  · exact lagrangianExtension_inclusion_right h₁ (seesawLagrangian_le hN hL₁' hL₂)
      (h₂.isLagrangian_sup hN hL₁' hLag₁' hL₂ hLag₂) θ τ hτ x
  · obtain ⟨m, hm⟩ := isLocallyCharacter_lagrangianExtension h₁ (seesawLagrangian_le hN hL₁' hL₂)
      (h₂.isLagrangian_sup hN hL₁' hLag₁' hL₂ hLag₂) θ τ hτ v
    exact ⟨m, fun y => hm (Subgroup.inclusion le_sup_left y)⟩

include h₂ hH hN hLag₂ in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (5): under the hypotheses of `seesawInnerExtension_eq`
and `H₁ ≤ H₂`, `Ind_{L₁ H₁}^{L₂ H₂} τ[θ]` is locally-`θ₂` on `L₂`, where `θ₂` is the
restriction of `θ` to `L₂`: `L₂` is central in `L₂ H₂`. -/
theorem isLocallyCharacter_seesawOuter :
    IsLocallyCharacter
      (BushnellKutzko.coindOfLe (seesawOuter_le (L₂ := L₂) hH hL₁')
        (lagrangianExtension h₁ (seesawLagrangian_le hN hL₁' hL₂)
          (h₂.isLagrangian_sup hN hL₁' hLag₁' hL₂ hLag₂) θ τ hτ))
      (Subgroup.inclusion (le_sup_left : L₂ ≤ L₂ ⊔ H₂)) (θ.comp (Subgroup.inclusion le_sup_right)) := by
  have hTS := seesawOuter_le (L₂ := L₂) hH hL₁'
  have : (L₁' ⊔ L₂ ⊔ H₁).FiniteIndex := h₁.finiteIndex_sup (L₁' ⊔ L₂)
  have hLT : L₂.subgroupOf (L₂ ⊔ H₂) ≤ (L₁' ⊔ L₂ ⊔ H₁).subgroupOf (L₂ ⊔ H₂) := fun x hx =>
    mem_subgroupOf.mpr ((le_sup_right.trans le_sup_left : L₂ ≤ L₁' ⊔ L₂ ⊔ H₁)
      (mem_subgroupOf.mp hx))
  have hLc : L₂.subgroupOf (L₂ ⊔ H₂) ≤ center (L₂ ⊔ H₂ : Subgroup G) := fun x hx => by
    have hx' : (x : G) ∈ L₂ := mem_subgroupOf.mp hx
    have hc := mem_centralizer_sup (le_centralizer_self_of_isLagrangian hL₂ hLag₂ hx')
      (h₂.le_centralizer (hL₂ hx'))
    exact Subgroup.mem_center_iff.mpr fun g => Subtype.ext (hc g g.2)
  have hτ' : IsLocallyCharacter (BushnellKutzko.subgroupOfRep hTS
      (lagrangianExtension h₁ (seesawLagrangian_le hN hL₁' hL₂)
        (h₂.isLagrangian_sup hN hL₁' hLag₁' hL₂ hLag₂) θ τ hτ)) (Subgroup.inclusion hLT)
      ((θ.comp (Subgroup.inclusion le_sup_right)).comp
        (Subgroup.subgroupOfEquivOfLe (le_sup_left : L₂ ≤ L₂ ⊔ H₂)).toMonoidHom) := by
    intro v
    obtain ⟨m, hm⟩ := isLocallyCharacter_lagrangianExtension h₁ (seesawLagrangian_le hN hL₁' hL₂)
      (h₂.isLagrangian_sup hN hL₁' hLag₁' hL₂ hLag₂) θ τ hτ v
    exact ⟨m, fun y => hm ⟨(y : G), mem_sup_right (mem_subgroupOf.mp y.2)⟩⟩
  have h := isLocallyCharacter_coind_of_le_center _ hLT hLc _ _ hτ'
  intro v
  obtain ⟨m, hm⟩ := h v
  exact ⟨m, fun y => hm ((Subgroup.subgroupOfEquivOfLe (le_sup_left : L₂ ≤ L₂ ⊔ H₂)).symm y)⟩

include h₂ hN hLag₂ in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (5), Mackey step: under the hypotheses of
`isLocallyCharacter_seesawOuter`, the restriction to `H₂` of `Ind_{L₁ H₁}^{L₂ H₂} τ[θ]` is
equivalent to `Ind_{L₁' H₁}^{H₂} τ[θ₁']`, since `L₂ H₂ = (L₁ H₁) H₂` and
`H₂ ∩ L₁ H₁ = L₁' H₁`. -/
def seesawMackeyEquiv :
    Representation.Equiv ((BushnellKutzko.coindOfLe (seesawOuter_le (L₂ := L₂) hH hL₁')
        (lagrangianExtension h₁ (seesawLagrangian_le hN hL₁' hL₂)
          (h₂.isLagrangian_sup hN hL₁' hLag₁' hL₂ hLag₂) θ τ hτ)).comp
        (Subgroup.inclusion (le_sup_right : H₂ ≤ L₂ ⊔ H₂)))
      (seesawInnerInduction h₁ hH hL₁' hLag₁' θ τ hτ) :=
  (BushnellKutzko.coindRestrictEquiv (seesawOuter_le (L₂ := L₂) hH hL₁') le_sup_right
    (sup_le_sup_right le_sup_left H₁) (seesawInner_le hH hL₁')
    (fun x hx hx₂ => by
      have := h₁.normal
      obtain ⟨l, hl, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      have hlH : l ∈ H₂ := by
        have := H₂.mul_mem hx₂ (H₂.inv_mem (hH hk))
        rwa [mul_inv_cancel_right] at this
      exact Subgroup.mul_mem_sup (h₂.sup_inf_le_left hN hL₁' hLag₁' hL₂ hLag₂ ⟨hl, hlH⟩) hk)
    (fun γ hγ => by
      have := h₂.normal
      obtain ⟨l, hl, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hγ
      exact ⟨l, (le_sup_right.trans le_sup_left : L₂ ≤ L₁' ⊔ L₂ ⊔ H₁) hl, u, hu, rfl⟩)
    _).trans
    (Clifford.coindEquivOfEquiv _ (equivOfRepresentationEq (congrArg
      (fun ρ => ρ.comp (Subgroup.subgroupOfEquivOfLe (seesawInner_le hH hL₁')).toMonoidHom)
      (seesawInnerExtension_eq h₁ h₂ hN hL₁' hLag₁' hL₂ hLag₂ θ τ hτ).symm)))

include h₂ hN hL₂ hLag₂ in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (5): under the hypotheses of
`isLocallyCharacter_seesawOuter`, `Ind_{L₁' H₁}^{H₂} τ[θ₁']` is locally-`θ₂` on `L₂ ∩ H₂`. -/
theorem locallyCharacterCompatible_seesawInnerInduction :
    LocallyCharacterCompatible L₂ H₂ (θ.comp (Subgroup.inclusion le_sup_right))
      (seesawInnerInduction h₁ hH hL₁' hLag₁' θ τ hτ) :=
  LocallyCharacterCompatible.of_equiv (seesawMackeyEquiv h₁ h₂ hH hN hL₁' hLag₁' hL₂ hLag₂ θ τ hτ)
    (locallyCharacterCompatible_of_isLocallyCharacter _
      (isLocallyCharacter_seesawOuter h₁ h₂ hH hN hL₁' hLag₁' hL₂ hLag₂ θ τ hτ))

include h₂ hN hL₂ hLag₂ in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (5): under the hypotheses of
`isLocallyCharacter_seesawOuter`, `Ind_{L₁ H₁}^{L₂ H₂} τ[θ]` is equivalent to the Lagrangian
extension `(Ind_{L₁' H₁}^{H₂} τ[θ₁'])[θ₂]` for `(H₂, N₂)` and `L₂`, from `H₂` to `L₂ H₂`. -/
def seesawOuterEquiv :
    (BushnellKutzko.coindOfLe (seesawOuter_le (L₂ := L₂) hH hL₁')
        (lagrangianExtension h₁ (seesawLagrangian_le hN hL₁' hL₂)
          (h₂.isLagrangian_sup hN hL₁' hLag₁' hL₂ hLag₂) θ τ hτ)).Equiv
      (lagrangianExtension h₂ hL₂ hLag₂ (θ.comp (Subgroup.inclusion le_sup_right))
        (seesawInnerInduction h₁ hH hL₁' hLag₁' θ τ hτ)
        (locallyCharacterCompatible_seesawInnerInduction h₁ h₂ hH hN hL₁' hLag₁' hL₂ hLag₂ θ τ
          hτ)) :=
  (equivOfRepresentationEq (eq_lagrangianExtension h₂ hL₂ hLag₂ _ _
    (locallyCharacterCompatible_of_isLocallyCharacter _
      (isLocallyCharacter_seesawOuter h₁ h₂ hH hN hL₁' hLag₁' hL₂ hLag₂ θ τ hτ)) _
    (fun _ => rfl) (isLocallyCharacter_seesawOuter h₁ h₂ hH hN hL₁' hLag₁' hL₂ hLag₂ θ τ hτ))).trans
    (lagrangianExtensionEquiv h₂ hL₂ hLag₂ _ _ _
      (seesawMackeyEquiv h₁ h₂ hH hN hL₁' hLag₁' hL₂ hLag₂ θ τ hτ))

include h₂ hN hL₂ hLag₂ in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (5), the identity
`LI_{H₂, N₂} LI^{H₂}_{H₁, N₁'} τ = LI_{H₁, N₁} τ` of its proof: for special pairs `(H₁, N₁)`,
`(H₂, N₂)` with `H₁ ≤ H₂` and `N₂ ≤ N₁`, Lagrangian subgroups `L₁'` of `N₁' = N₁ ∩ H₂` and `L₂`
of `N₂`, a character `θ` of `L₁ = L₁' L₂` and a representation `τ` of `H₁` that is locally-`θ`
on `L₁ ∩ H₁`, `Ind_{L₁ H₁}^G τ[θ]` is equivalent to
`Ind_{L₂ H₂}^G (Ind_{L₁' H₁}^{H₂} τ[θ₁'])[θ₂]`, where `θ₁'` and `θ₂` are the restrictions of `θ`
to `L₁'` and `L₂`. -/
def lagrangianInductionSeesawEquiv :
    (lagrangianInduction h₁ (seesawLagrangian_le hN hL₁' hL₂)
        (h₂.isLagrangian_sup hN hL₁' hLag₁' hL₂ hLag₂) θ τ hτ).Equiv
      (lagrangianInduction h₂ hL₂ hLag₂ (θ.comp (Subgroup.inclusion le_sup_right))
        (seesawInnerInduction h₁ hH hL₁' hLag₁' θ τ hτ)
        (locallyCharacterCompatible_seesawInnerInduction h₁ h₂ hH hN hL₁' hLag₁' hL₂ hLag₂ θ τ
          hτ)) :=
  (FiniteRep.coindTransEquiv (seesawOuter_le (L₂ := L₂) hH hL₁') _).symm.trans
    (Clifford.coindEquivOfEquiv _ (seesawOuterEquiv h₁ h₂ hH hN hL₁' hLag₁' hL₂ hLag₂ θ τ hτ))

end Induction

end Langlands.KazhdanPatterson
