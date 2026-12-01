import Langlands.Covering.KazhdanPatterson.SpecialPairSeesawInduction
import Langlands.Covering.KazhdanPatterson.WellMatchedTransferProperties

/-! # Independence of the well-matched transfer from the special pair

Kaplan–Lapid–Zou, Lemma 3.20, on objects. For `i = 1, 2` let `(H_i, N_i)` and `(H_i', N_i')` be
special pairs with kernel `A_i` in a group `G_i`, with `H_i ≤ H_i'` and `N_i' ≤ N_i`, and let
`ι : H₁ ≃* H₂` be the restriction of `ι' : H₁' ≃* H₂'`. Then the transfer of a representation `π`
of `G₁` through `(H_i, N_i)` is isomorphic to its transfer through `(H_i', N_i')`, for `π`
locally-`χ₁` on `Z_{N₁}(G₁) = N₁ ∩ Z(G₁)`.

The transfers are the Library's `wellMatchedTransfer`, which is defined with explicit Lagrangian
subgroups and characters. Here `P_i` is a Lagrangian subgroup of `N_i ∩ H_i'`, `L_i` a Lagrangian
subgroup of `N_i'`, and `θ_i` a character of `P_i L_i`, which is a Lagrangian subgroup of `N_i`
(`IsSpecialPair.isLagrangian_sup`). The transfer through `(H_i, N_i)` uses `P_i L_i` and `θ_i`;
the transfer through `(H_i', N_i')` uses `L_i` and the restriction `θ_i'` of `θ_i` to `L_i`. The
isomorphism `ι'` carries `P₁` onto `P₂` (`hιP`) and `θ₁` on `P₁` to `θ₂` on `P₂` (`hθιP`). The
congruence hypotheses of both transfers follow (`congruous_sup_right`, `congruous_sup`).

The proof follows the source: Lemma 3.16 (5) (`lagrangianInductionSeesawEquiv`) for `G₁` and
for `G₂`, and the transport of the inner induction `Ind_{P₁ H₁}^{H₁'}` along `ι'`
(`seesawInnerInductionTransportEquiv`). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG₁ uG₂ uV uW

section Transport

variable {G₁ : Type uG₁} [Group G₁] {G₂ : Type uG₂} [Group G₂]

/-- An isomorphism `α : U₁ ≃* U₂` of subgroups that matches `K₁` with `K₂` and `K₁'` with `K₂'`
matches `K₁ ⊔ K₁'` with `K₂ ⊔ K₂'`, when all four lie in `U₁` and `U₂`. -/
theorem mem_sup_iff_of_mulEquiv {U₁ : Subgroup G₁} {U₂ : Subgroup G₂} (α : U₁ ≃* U₂)
    {K₁ K₁' : Subgroup G₁} {K₂ K₂' : Subgroup G₂} (hK₁ : K₁ ≤ U₁) (hK₁' : K₁' ≤ U₁)
    (hK₂ : K₂ ≤ U₂) (hK₂' : K₂' ≤ U₂) (h : ∀ x : U₁, (x : G₁) ∈ K₁ ↔ (α x : G₂) ∈ K₂)
    (h' : ∀ x : U₁, (x : G₁) ∈ K₁' ↔ (α x : G₂) ∈ K₂') (x : U₁) :
    (x : G₁) ∈ K₁ ⊔ K₁' ↔ (α x : G₂) ∈ K₂ ⊔ K₂' := by
  have hmap : ∀ {K₁ : Subgroup G₁} {K₂ : Subgroup G₂},
      (∀ x : U₁, (x : G₁) ∈ K₁ ↔ (α x : G₂) ∈ K₂) →
        (K₁.subgroupOf U₁).map α.toMonoidHom = K₂.subgroupOf U₂ := fun h => by
    ext y
    rw [Subgroup.mem_map_equiv, mem_subgroupOf, mem_subgroupOf, h, α.apply_symm_apply]
  calc (x : G₁) ∈ K₁ ⊔ K₁' ↔ x ∈ K₁.subgroupOf U₁ ⊔ K₁'.subgroupOf U₁ := by
        rw [← subgroupOf_sup hK₁ hK₁', mem_subgroupOf]
    _ ↔ α x ∈ (K₁.subgroupOf U₁ ⊔ K₁'.subgroupOf U₁).map α.toMonoidHom := by
        rw [Subgroup.mem_map_equiv, α.symm_apply_apply]
    _ ↔ (α x : G₂) ∈ K₂ ⊔ K₂' := by
        rw [Subgroup.map_sup, hmap h, hmap h', ← subgroupOf_sup hK₂ hK₂', mem_subgroupOf]

variable {K₁ U₁ : Subgroup G₁} {K₂ U₂ : Subgroup G₂} (hKU₁ : K₁ ≤ U₁) (hKU₂ : K₂ ≤ U₂)
  (α : U₁ ≃* U₂) (hα : ∀ x : U₁, (x : G₁) ∈ K₁ ↔ (α x : G₂) ∈ K₂)
  {W : Type uW} [AddCommGroup W] [Module ℂ W] (ρ₁ : Representation ℂ K₁ W)
  (ρ₂ : Representation ℂ K₂ W)

/-- Coinduction is transported along isomorphisms: if `α : U₁ ≃* U₂` carries `K₁ ≤ U₁` onto
`K₂ ≤ U₂` and `ρ₂ ∘ α = ρ₁` on `K₁`, then `Ind_{K₁}^{U₁} ρ₁ ∘ α⁻¹ ≃ Ind_{K₂}^{U₂} ρ₂`, by
`f ↦ f ∘ α⁻¹`. This generalizes the Library's `Clifford.coindCompEquiv` (an automorphism of
one group) to an isomorphism between two groups. -/
def coindOfLeMulEquivEquiv
    (hρ : ∀ (x : U₁) (hx : (x : G₁) ∈ K₁), ρ₂ ⟨α x, (hα x).mp hx⟩ = ρ₁ ⟨x, hx⟩) :
    Representation.Equiv ((BushnellKutzko.coindOfLe hKU₁ ρ₁).comp α.symm.toMonoidHom)
      (BushnellKutzko.coindOfLe hKU₂ ρ₂) where
  toFun f := ⟨fun y => f.1 (α.symm y), by
    intro k y
    have hk : ((α.symm (k : U₂) : U₁) : G₁) ∈ K₁ :=
      (hα _).mpr (by rw [α.apply_symm_apply]; exact k.2)
    have e := f.2 (⟨α.symm k, hk⟩ : K₁.subgroupOf U₁) (α.symm y)
    have hρk : ρ₁ ⟨_, hk⟩ = ρ₂ ⟨k, k.2⟩ := by
      rw [← hρ _ hk]
      congr 1
      exact Subtype.ext (congrArg (fun u : U₂ => (u : G₂)) (α.apply_symm_apply (k : U₂)))
    change f.1 (α.symm ((k : U₂) * y)) = ρ₂ ⟨k, k.2⟩ (f.1 (α.symm y))
    rw [map_mul, ← hρk]
    exact e⟩
  invFun f := ⟨fun x => f.1 (α x), by
    intro k x
    have hk : ((α (k : U₁) : U₂) : G₂) ∈ K₂ := (hα _).mp k.2
    have e := f.2 (⟨α k, hk⟩ : K₂.subgroupOf U₂) (α x)
    change f.1 (α ((k : U₁) * x)) = ρ₁ ⟨k, k.2⟩ (f.1 (α x))
    rw [map_mul, ← hρ _ k.2]
    exact e⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    simp
  right_inv f := by
    apply Subtype.ext
    funext y
    simp
  map_add' f f' := rfl
  map_smul' a f := rfl
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.1 (α.symm x * α.symm g) = f.1 (α.symm (x * g))
    rw [map_mul]

end Transport

section PairChange

variable {G₁ : Type uG₁} [Group G₁] {G₂ : Type uG₂} [Group G₂]
  {A₁ H₁' N₁' H₁ N₁ : Subgroup G₁} {A₂ H₂' N₂' H₂ N₂ : Subgroup G₂}
  (h₁' : IsSpecialPair A₁ H₁' N₁') (h₁ : IsSpecialPair A₁ H₁ N₁)
  (h₂' : IsSpecialPair A₂ H₂' N₂') (h₂ : IsSpecialPair A₂ H₂ N₂)
  (hH₁ : H₁ ≤ H₁') (hN₁ : N₁' ≤ N₁) (hH₂ : H₂ ≤ H₂') (hN₂ : N₂' ≤ N₂)
  {P₁ L₁ : Subgroup G₁} (hP₁ : P₁ ≤ N₁ ⊓ H₁') (hLagP₁ : IsLagrangian (P₁.subgroupOf (N₁ ⊓ H₁')))
  (hL₁ : L₁ ≤ N₁') (hLag₁ : IsLagrangian (L₁.subgroupOf N₁')) (θ₁ : (P₁ ⊔ L₁ : Subgroup G₁) →* ℂˣ)
  {P₂ L₂ : Subgroup G₂} (hP₂ : P₂ ≤ N₂ ⊓ H₂') (hLagP₂ : IsLagrangian (P₂.subgroupOf (N₂ ⊓ H₂')))
  (hL₂ : L₂ ≤ N₂') (hLag₂ : IsLagrangian (L₂.subgroupOf N₂')) (θ₂ : (P₂ ⊔ L₂ : Subgroup G₂) →* ℂˣ)
  (ι' : H₁' ≃* H₂') (ι : H₁ ≃* H₂)
  (hιι' : ∀ x : H₁, ((ι x : H₂) : G₂) = (ι' (Subgroup.inclusion hH₁ x) : G₂))
  (hιP : ∀ x : H₁', (x : G₁) ∈ P₁ ↔ ((ι' x : H₂') : G₂) ∈ P₂)
  (hθιP : ∀ (x : H₁') (hx₁ : (x : G₁) ∈ P₁) (hx₂ : ((ι' x : H₂') : G₂) ∈ P₂),
    θ₂ ⟨ι' x, mem_sup_left hx₂⟩ = θ₁ ⟨x, mem_sup_left hx₁⟩)

include hH₁ hιι' in
/-- If `H₁ ≤ H₁'` and `ι : H₁ ≃* H₂` is the restriction of `ι' : H₁' ≃* H₂'` (`hιι'`), then
`ι'` carries `H₁` onto `H₂`: for `x ∈ H₁'`, `x ∈ H₁` if and only if `ι' x ∈ H₂`. -/
theorem mem_iff_of_restriction (x : H₁') : (x : G₁) ∈ H₁ ↔ ((ι' x : H₂') : G₂) ∈ H₂ := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have e := hιι' ⟨x, hx⟩
    have hx' : Subgroup.inclusion hH₁ ⟨x, hx⟩ = x := Subtype.ext rfl
    rw [hx'] at e
    rw [← e]
    exact (ι ⟨x, hx⟩).2
  · set y := ι.symm ⟨ι' x, hx⟩
    have e := hιι' y
    rw [ι.apply_symm_apply] at e
    have hxy : Subgroup.inclusion hH₁ y = x := ι'.injective (Subtype.ext e.symm)
    rw [← hxy]
    exact y.2

include h₁' hN₁ hL₁ hLagP₁ hιP hθιP in
/-- Let `(H₁', N₁')` be a special pair with `N₁' ≤ N₁`, `P₁` a Lagrangian subgroup of
`N₁ ∩ H₁'` and `L₁ ≤ N₁'`. If `ι'` carries `P₁` onto `P₂` (`hιP`) and `θ₂ ∘ ι' = θ₁` on `P₁`
(`hθιP`), then the restrictions `θ₁'`, `θ₂'` of `θ₁`, `θ₂` to `L₁`, `L₂` correspond under `ι'`
on `L₁ ∩ H₁'`, which lies in `P₁`: the congruence hypothesis of `wellMatchedTransfer` for
`(H_i', N_i')`. -/
theorem congruous_sup_right : ∀ (x : H₁') (hx₁ : (x : G₁) ∈ L₁) (hx₂ : ((ι' x : H₂') : G₂) ∈ L₂),
    (θ₂.comp (Subgroup.inclusion le_sup_right)) ⟨ι' x, hx₂⟩ =
      (θ₁.comp (Subgroup.inclusion le_sup_right)) ⟨x, hx₁⟩ := by
  intro x hx₁ _
  have hxP : (x : G₁) ∈ P₁ :=
    mem_of_mem_center_of_isLagrangian hLagP₁ ⟨hN₁ (hL₁ hx₁), x.2⟩ fun n hn =>
      h₁'.le_centralizer (hL₁ hx₁) n hn.2
  exact hθιP x hxP ((hιP x).mp hxP)

include h₁ hH₁ hN₁ hP₁ hL₁ hLagP₁ hιι' hιP hθιP in
/-- Let `(H₁, N₁)` be a special pair, `H₁ ≤ H₁'`, `N₁' ≤ N₁`, `P₁ ≤ N₁ ∩ H₁'` a Lagrangian
subgroup of `N₁ ∩ H₁'` and `L₁ ≤ N₁'`. If `ι` is the restriction of `ι'` (`hιι'`), `ι'`
carries `P₁` onto `P₂` (`hιP`) and `θ₂ ∘ ι' = θ₁` on `P₁` (`hθιP`), then `θ₁` and `θ₂`
correspond under `ι` on `P₁ L₁ ∩ H₁`, which lies in `P₁`: the congruence hypothesis of
`wellMatchedTransfer` for `(H_i, N_i)`. -/
theorem congruous_sup : ∀ (x : H₁) (hx₁ : (x : G₁) ∈ P₁ ⊔ L₁)
    (hx₂ : ((ι x : H₂) : G₂) ∈ P₂ ⊔ L₂), θ₂ ⟨ι x, hx₂⟩ = θ₁ ⟨x, hx₁⟩ := by
  intro x hx₁ hx₂
  have hxP : (x : G₁) ∈ P₁ :=
    mem_of_mem_center_of_isLagrangian hLagP₁ ⟨seesawLagrangian_le hN₁ hP₁ hL₁ hx₁, hH₁ x.2⟩
      fun n hn => (h₁.le_centralizer hn.1 x x.2).symm
  have e : (⟨ι x, hx₂⟩ : (P₂ ⊔ L₂ : Subgroup G₂)) =
      ⟨ι' (Subgroup.inclusion hH₁ x), mem_sup_left ((hιP _).mp hxP)⟩ := Subtype.ext (hιι' x)
  rw [e]
  exact hθιP (Subgroup.inclusion hH₁ x) hxP ((hιP _).mp hxP)

include hH₁ hH₂ hP₁ hP₂ hιι' hιP in
/-- If `H_i ≤ H_i'`, `P_i ≤ N_i ∩ H_i'`, `ι` is the restriction of `ι'` and `ι'` carries `P₁`
onto `P₂`, then `ι'` carries `P₁ H₁` onto `P₂ H₂`. -/
theorem mem_seesawInner_iff (x : H₁') :
    (x : G₁) ∈ P₁ ⊔ H₁ ↔ ((ι' x : H₂') : G₂) ∈ P₂ ⊔ H₂ :=
  mem_sup_iff_of_mulEquiv ι' (hP₁.trans inf_le_right) hH₁ (hP₂.trans inf_le_right) hH₂ hιP
    (mem_iff_of_restriction hH₁ ι' ι hιι') x

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H₁ V)
  (hσ₁ : LocallyCharacterCompatible (P₁ ⊔ L₁) H₁ θ₁ σ)
  (hσ₂ : LocallyCharacterCompatible (P₂ ⊔ L₂) H₂ θ₂ (σ.comp ι.symm.toMonoidHom))

include hH₁ hH₂ hιι' hιP hθιP in
/-- For special pairs `(H_i, N_i)`, `H_i ≤ H_i'`, Lagrangian subgroups `P_i` of `N_i ∩ H_i'`,
`ι` the restriction of `ι'`, `ι'` carrying `P₁` onto `P₂` with `θ₂ ∘ ι' = θ₁` on `P₁`, and a
representation `σ` of `H₁` that is locally-`θ₁` on `P₁ L₁ ∩ H₁` (with `σ ∘ ι⁻¹` locally-`θ₂` on
`P₂ L₂ ∩ H₂`): the extension `σ[θ₁]` of `σ` to `P₁ H₁` (`seesawInnerExtension`) is carried by
`ι'` to the extension `(σ ∘ ι⁻¹)[θ₂]` to `P₂ H₂`. By uniqueness (the Library's
`eq_locallyCharacterExtension`), since the transported representation restricts to `σ` on `H₁`
and is locally-`θ₁` on `P₁`. -/
theorem seesawInnerExtension_transport (x : H₁') (hx : (x : G₁) ∈ P₁ ⊔ H₁) :
    seesawInnerExtension h₂ hP₂ hLagP₂ θ₂ (σ.comp ι.symm.toMonoidHom) hσ₂
        ⟨ι' x, (mem_seesawInner_iff hH₁ hH₂ hP₁ hP₂ ι' ι hιι' hιP x).mp hx⟩ =
      seesawInnerExtension h₁ hP₁ hLagP₁ θ₁ σ hσ₁ ⟨x, hx⟩ := by
  have hle₁ := seesawInner_le hH₁ hP₁
  let β : (P₁ ⊔ H₁ : Subgroup G₁) →* (P₂ ⊔ H₂ : Subgroup G₂) :=
    { toFun := fun y => ⟨ι' ⟨y, hle₁ y.2⟩,
        (mem_seesawInner_iff hH₁ hH₂ hP₁ hP₂ ι' ι hιι' hιP _).mp y.2⟩
      map_one' := Subtype.ext (by
        change ((ι' 1 : H₂') : G₂) = 1
        rw [map_one]; rfl)
      map_mul' := fun y z => Subtype.ext (by
        change ((ι' (⟨y, hle₁ y.2⟩ * ⟨z, hle₁ z.2⟩) : H₂') : G₂) = _
        rw [map_mul]; rfl) }
  have key : (seesawInnerExtension h₂ hP₂ hLagP₂ θ₂ (σ.comp ι.symm.toMonoidHom) hσ₂).comp β =
      seesawInnerExtension h₁ hP₁ hLagP₁ θ₁ σ hσ₁ := by
    unfold seesawInnerExtension
    refine eq_locallyCharacterExtension (k := ℂ) P₁ H₁ _ _ _ _ _ σ _ _ (fun y => ?_)
      (fun v => ?_)
    · have e : β (Subgroup.inclusion le_sup_right y) =
          Subgroup.inclusion le_sup_right (ι y) :=
        Subtype.ext (hιι' y).symm
      rw [MonoidHom.comp_apply, e]
      rw [locallyCharacterExtension_inclusion_right]
      change σ (ι.symm (ι y)) = σ y
      rw [ι.symm_apply_apply]
    · obtain ⟨m, hm⟩ := (show IsLocallyCharacter
          (seesawInnerExtension h₂ hP₂ hLagP₂ θ₂ (σ.comp ι.symm.toMonoidHom) hσ₂)
          (Subgroup.inclusion le_sup_left) (θ₂.comp (Subgroup.inclusion le_sup_left)) from
        isLocallyCharacter_locallyCharacterExtension (k := ℂ) _ _ _ _ _ _ _ _ _) v
      refine ⟨m, fun z => ?_⟩
      have hz := hm ⟨ι' ⟨z, hP₁ z.2 |>.2⟩, (hιP _).mp z.2⟩
      have e : β (Subgroup.inclusion le_sup_left z) =
          Subgroup.inclusion le_sup_left
            (⟨ι' ⟨z, (hP₁ z.2).2⟩, (hιP _).mp z.2⟩ : P₂) := Subtype.ext rfl
      have hθ : (θ₂.comp (Subgroup.inclusion le_sup_left))
            ⟨ι' ⟨z, (hP₁ z.2).2⟩, (hιP _).mp z.2⟩ =
          (θ₁.comp (Subgroup.inclusion le_sup_left)) z :=
        hθιP ⟨z, (hP₁ z.2).2⟩ z.2 ((hιP _).mp z.2)
      rw [MonoidHom.comp_apply, e, ← hθ]
      exact hz
  rw [← key]
  rfl

variable (hι'N : ∀ x : H₁', (x : G₁) ∈ N₁' ↔ ((ι' x : H₂') : G₂) ∈ N₂')
  (hιN : ∀ x : H₁, (x : G₁) ∈ N₁ ↔ ((ι x : H₂) : G₂) ∈ N₂)

/-- Under the hypotheses of `seesawInnerExtension_transport`, the transport along `ι'` of the
inner induction: `Ind_{P₁ H₁}^{H₁'} σ[θ₁] ∘ ι'⁻¹` is equivalent to
`Ind_{P₂ H₂}^{H₂'} (σ ∘ ι⁻¹)[θ₂]` (`seesawInnerInduction`). -/
def seesawInnerInductionTransportEquiv :
    Representation.Equiv ((seesawInnerInduction h₁ hH₁ hP₁ hLagP₁ θ₁ σ hσ₁).comp
        ι'.symm.toMonoidHom)
      (seesawInnerInduction h₂ hH₂ hP₂ hLagP₂ θ₂ (σ.comp ι.symm.toMonoidHom) hσ₂) :=
  coindOfLeMulEquivEquiv (seesawInner_le hH₁ hP₁) (seesawInner_le hH₂ hP₂) ι'
    (mem_seesawInner_iff hH₁ hH₂ hP₁ hP₂ ι' ι hιι' hιP) _ _
    (seesawInnerExtension_transport h₁ h₂ hH₁ hH₂ hP₁ hLagP₁ θ₁ hP₂ hLagP₂ θ₂ ι' ι hιι' hιP
      hθιP σ hσ₁ hσ₂)

variable (hAL₁ : A₁ ≤ L₁)
  (hθ₁ : Function.Injective ((θ₁.comp (Subgroup.inclusion le_sup_right)).comp
    (Subgroup.inclusion hAL₁)))
  (hAc₁ : A₁ ≤ center G₁) [IsCyclic A₁] [Finite A₁]

include hAc₁ hθ₁ in
/-- An algebraic generalization of Kaplan–Lapid–Zou, Lemma 3.20, on objects. For `i = 1, 2` let
`(H_i, N_i)` and `(H_i', N_i')` be special pairs with kernel `A_i` in `G_i`, with `H_i ≤ H_i'`
and `N_i' ≤ N_i`, where `A₁` is central, finite and cyclic. Let `P_i` be a Lagrangian subgroup of
`N_i ∩ H_i'`, `L_i` a Lagrangian subgroup of `N_i'` with `A₁ ≤ L₁`, and `θ_i` a character of
`P_i L_i`, with `θ₁` injective on `A₁`; write `θ_i'` for the restriction of `θ_i` to `L_i`. Let
`ι' : H₁' ≃* H₂'` match `N₁'` with `N₂'` and `P₁` with `P₂`, with `θ₂ ∘ ι' = θ₁` on `P₁`, and
let `ι : H₁ ≃* H₂` be the restriction of `ι'` and match `N₁` with `N₂`. Then every
representation `π` of `G₁` that is locally-`χ₁` on `Z_{N₁}(G₁) = N₁ ∩ Z(G₁)`, for the
restriction `χ₁` of `θ₁`, has isomorphic transfers through `(H_i', N_i')` along `(θ₁', θ₂')`
and through `(H_i, N_i)` along `(θ₁, θ₂)`. -/
def wellMatchedTransferPairEquiv (π : Representation ℂ G₁ V)
    (hπ : IsLocallyCharacter π (N₁ ⊓ center G₁).subtype
      (θ₁.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian
        (h₁'.isLagrangian_sup hN₁ hP₁ hLagP₁ hL₁ hLag₁))))) :
    (wellMatchedTransfer h₁' h₂' hL₁ hLag₁ (θ₁.comp (Subgroup.inclusion le_sup_right)) hL₂ hLag₂
        (θ₂.comp (Subgroup.inclusion le_sup_right)) ι' hι'N
        (congruous_sup_right h₁' hN₁ hLagP₁ hL₁ θ₁ θ₂ ι' hιP hθιP) π).Equiv
      (wellMatchedTransfer h₁ h₂ (seesawLagrangian_le hN₁ hP₁ hL₁)
        (h₁'.isLagrangian_sup hN₁ hP₁ hLagP₁ hL₁ hLag₁) θ₁ (seesawLagrangian_le hN₂ hP₂ hL₂)
        (h₂'.isLagrangian_sup hN₂ hP₂ hLagP₂ hL₂ hLag₂) θ₂ ι hιN
        (congruous_sup h₁ hH₁ hN₁ hP₁ hLagP₁ hL₁ θ₁ θ₂ ι' ι hιι' hιP hθιP) π) :=
  let σ := lagrangianRestriction h₁ (seesawLagrangian_le hN₁ hP₁ hL₁)
    (h₁'.isLagrangian_sup hN₁ hP₁ hLagP₁ hL₁ hLag₁) θ₁ π
  have hσ₁ := locallyCharacterCompatible_lagrangianRestriction h₁
    (seesawLagrangian_le hN₁ hP₁ hL₁) (h₁'.isLagrangian_sup hN₁ hP₁ hLagP₁ hL₁ hLag₁) θ₁ π
  have hσ₂ := locallyCharacterCompatible_transferRestriction h₁
    (seesawLagrangian_le hN₁ hP₁ hL₁) (h₁'.isLagrangian_sup hN₁ hP₁ hLagP₁ hL₁ hLag₁) θ₁
    (seesawLagrangian_le hN₂ hP₂ hL₂) θ₂ ι hιN
    (congruous_sup h₁ hH₁ hN₁ hP₁ hLagP₁ hL₁ θ₁ θ₂ ι' ι hιι' hιP hθιP) π
  -- `π ≃ LI_{P₁ L₁, θ₁} σ ≃ LI_{L₁, θ₁'} (Ind_{P₁ H₁}^{H₁'} σ[θ₁])`
  let e₀ := (lagrangianInductionRestrictionEquiv h₁ (seesawLagrangian_le hN₁ hP₁ hL₁)
    (h₁'.isLagrangian_sup hN₁ hP₁ hLagP₁ hL₁ hLag₁) θ₁ (hAL₁.trans le_sup_right) hθ₁ hAc₁ π
    hπ).trans (lagrangianInductionSeesawEquiv h₁ h₁' hH₁ hN₁ hP₁ hLagP₁ hL₁ hLag₁ θ₁ σ hσ₁)
  -- `LR_{θ₁'} π ≃ Ind_{P₁ H₁}^{H₁'} σ[θ₁]`
  let e₁ := (lagrangianRestrictionEquivOfEquiv h₁' hL₁ hLag₁
    (θ₁.comp (Subgroup.inclusion le_sup_right)) e₀).trans
    (lagrangianRestrictionInductionEquiv h₁' hL₁ hLag₁ (θ₁.comp (Subgroup.inclusion le_sup_right))
      hAL₁ hθ₁ _ _)
  -- `LR_{θ₁'} π ∘ ι'⁻¹ ≃ Ind_{P₂ H₂}^{H₂'} (σ ∘ ι⁻¹)[θ₂]`
  let e₂ := (equivCompOfEq e₁ ι'.symm.toMonoidHom
    ((seesawInnerInduction h₁ hH₁ hP₁ hLagP₁ θ₁ σ hσ₁).comp ι'.symm.toMonoidHom)
    fun _ => rfl).trans
    (seesawInnerInductionTransportEquiv h₁ h₂ hH₁ hH₂ hP₁ hLagP₁ θ₁ hP₂ hLagP₂ θ₂ ι' ι hιι'
      hιP hθιP σ hσ₁ hσ₂)
  (lagrangianInductionEquivOfEquiv h₂' hL₂ hLag₂ (θ₂.comp (Subgroup.inclusion le_sup_right)) _
      (locallyCharacterCompatible_seesawInnerInduction h₂ h₂' hH₂ hN₂ hP₂ hLagP₂ hL₂ hLag₂ θ₂
        _ hσ₂) e₂).trans
    (lagrangianInductionSeesawEquiv h₂ h₂' hH₂ hN₂ hP₂ hLagP₂ hL₂ hLag₂ θ₂ _ hσ₂).symm

end PairChange

end Langlands.KazhdanPatterson
