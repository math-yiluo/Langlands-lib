import Langlands.Covering.KazhdanPatterson.LagrangianInductionMultiplicity
import Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition
import Langlands.Covering.KazhdanPatterson.SpecialPairDuality
import Langlands.Covering.KazhdanPatterson.WellMatchedTransferProperties

/-! # Multiplicities in the restriction from `G` to `H`

Kaplan–Lapid–Zou, Proposition 3.10 (3): let `(H, N)` be a special pair in `G` with central, finite
and cyclic kernel `A`, `L ≥ A` a Lagrangian subgroup of `N` and `θ` a character of `L` injective
on `A`. The restriction to `H` of a representation `π` of `G` that is locally-`θ` on
`Z_N(G) = N ∩ Z(G)` is isomorphic to the direct sum, over the characters `χ` of
`Z(N) = L ∩ Z_G(N)` that agree with `θ` on `L ∩ Z(G)`, of `d = [N : L]` copies of the Lagrangian
restriction `π^(θ_χ)` of `π` along `L`, where `θ_χ` is a chosen character of `L` extending `χ`.
The number of these `χ` is `[Z(N) : Z_{Z(N)}(G)] = [N ∩ H : Z_{N ∩ H}(G)]`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

open scoped DirectSum

universe uG uV uI

section InternalDirectSum

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ι : Type uI} [DecidableEq ι]

/-- An internal direct sum decomposition `V = ⊕ᵢ pᵢ` into subspaces on which representations
`σ i` act by `ρ` gives an isomorphism `⊕ᵢ σ i ≅ ρ`, the sum of the inclusions. -/
def directSumInternalEquiv (ρ : Representation ℂ G V) {p : ι → Submodule ℂ V}
    (hp : DirectSum.IsInternal p) (σ : ∀ i, Representation ℂ G (p i))
    (hσ : ∀ i g (v : p i), (σ i g v : V) = ρ g v) :
    (Representation.directSum σ).Equiv ρ :=
  Representation.Equiv.mk (LinearEquiv.ofBijective (DirectSum.coeLinearMap p) hp) fun g => by
    refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun v => ?_
    change DirectSum.coeLinearMap p (Representation.directSum σ g
        (DirectSum.lof ℂ ι (fun i => p i) i v)) =
      ρ g (DirectSum.coeLinearMap p (DirectSum.lof ℂ ι (fun i => p i) i v))
    rw [Representation.directSum_apply, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof,
      DirectSum.coeLinearMap_lof]
    exact hσ i g v

@[simp]
theorem directSumInternalEquiv_lof (ρ : Representation ℂ G V) {p : ι → Submodule ℂ V}
    (hp : DirectSum.IsInternal p) (σ : ∀ i, Representation ℂ G (p i))
    (hσ : ∀ i g (v : p i), (σ i g v : V) = ρ g v) (i : ι) (v : p i) :
    directSumInternalEquiv ρ hp σ hσ (DirectSum.lof ℂ ι (fun i => p i) i v) = v :=
  DirectSum.coeLinearMap_lof p i v

end InternalDirectSum

section Lagrangian

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The characters of `L` agreeing with `θ` on `L ∩ Z(G)` are parametrized by their restriction
`χ` to `Z(N) = L ∩ Z_G(N)`, which agrees with `θ` on `L ∩ Z(G)`, together with an extension of
`χ` to `L`. -/
def centerCharacterSigmaEquiv :
    {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ center G → θ' z = θ z} ≃
      Σ χ : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
          ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ center G → χ z = θ z},
        {θ' : L →* ℂˣ // θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1} where
  toFun θ' := ⟨⟨θ'.1.comp ((centralizer (N : Set G)).subgroupOf L).subtype,
    fun z hz => θ'.2 z hz⟩, θ'.1, rfl⟩
  invFun p := ⟨p.2.1, fun z hz =>
    (DFunLike.congr_fun p.2.2 ⟨z, mem_subgroupOf.mpr (center_le_centralizer _ hz)⟩).trans
      (p.1.2 _ hz)⟩
  left_inv _ := rfl
  right_inv p := Sigma.subtype_ext (Subtype.ext p.2.2) rfl

include hLN in
/-- A representation of `G` that is locally-`θ` on `Z_N(G) = N ∩ Z(G)` is locally-`θ` on
`L ∩ Z(G)` in the sense of `LocallyCharacterCompatible`. -/
theorem locallyCharacterCompatible_center_of_isLocallyCharacter (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    LocallyCharacterCompatible L (center G) θ (π.comp (center G).subtype) := by
  intro v
  obtain ⟨m, hm⟩ := hπ v
  exact ⟨m, fun z hz => hm ⟨z, hLN z.2, hz⟩⟩

/-- A character of `L` agreeing with `θ` on `L ∩ Z(G)` is injective on a central subgroup
`A ≤ L` when `θ` is. -/
theorem injective_comp_inclusion_of_eqOn_center (hAL : A ≤ L)
    (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL))) (hAc : A ≤ center G)
    {θ' : L →* ℂˣ} (hθ' : ∀ z : L, (z : G) ∈ center G → θ' z = θ z) :
    Function.Injective (θ'.comp (Subgroup.inclusion hAL)) := by
  have he : θ'.comp (Subgroup.inclusion hAL) = θ.comp (Subgroup.inclusion hAL) :=
    MonoidHom.ext fun a => hθ' _ (hAc a.2)
  rw [he]
  exact hθ

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include h hLN hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (4): `L ∩ Z(G)` has finite index in `L`. -/
theorem IsSpecialPair.finiteIndex_center_subgroupOf_of_le :
    ((center G).subgroupOf L).FiniteIndex := by
  have := h.finiteIndex_centralizer hLN
  exact finiteIndex_center_subgroupOf hAc (h.commutator_mem_of_le hLN)

open scoped Classical in
include h hLN hLag hAc in
/-- Kaplan–Lapid–Zou (2.3b) for `L`: for a representation `π` of `G` that is locally-`θ` on
`Z_N(G)`, `V` is the internal direct sum of the parts `V^(θ')` along `L`, `θ'` running over the
characters of `L` that agree with `θ` on `L ∩ Z(G)`. -/
theorem IsSpecialPair.isInternal_characterPart (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    DirectSum.IsInternal fun θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ center G → θ' z = θ z} =>
      characterPart π L.subtype θ'.1 := by
  have := h.finiteIndex_center_subgroupOf_of_le hLN hAc
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · exact (iSupIndep_characterPart π L.subtype fun y y' =>
      congrArg Subtype.val (mul_comm_of_isLagrangian hLN hLag y y')).comp Subtype.val_injective
  · exact iSup_characterPart_eq_top π (le_centralizer_self_of_isLagrangian hLN hLag)
      (le_centralizer_iff.mpr (center_le_centralizer _)) θ
      (locallyCharacterCompatible_center_of_isLocallyCharacter hLN hLag θ π hπ)

open scoped Classical in
include hAc in
/-- Kaplan–Lapid–Zou, proof of Proposition 3.10 (3): the restriction to `H` of a representation
`π` of `G` that is locally-`θ` on `Z_N(G)` is the direct sum of the Lagrangian restrictions
`π^(θ')`, `θ'` running over the characters of `L` that agree with `θ` on `L ∩ Z(G)`. -/
def restrictLagrangianRestrictionEquiv (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    Representation.Equiv (π.comp H.subtype)
      (Representation.directSum
        fun θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ center G → θ' z = θ z} =>
          lagrangianRestriction h hLN hLag θ'.1 π) :=
  (directSumInternalEquiv (π.comp H.subtype)
    (p := fun θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ center G → θ' z = θ z} =>
      (restrictCharacterPart (L ⊔ H) L (h.le_centralizer_sup_of_isLagrangian hLN hLag) θ'.1
        π).toSubmodule)
    (h.isInternal_characterPart hLN hLag θ hAc π hπ)
    (fun θ' => lagrangianRestriction h hLN hLag θ'.1 π)
    fun θ' x v => coe_lagrangianRestriction_apply h hLN hLag θ'.1 π x v).symm

include h hLN hLag hAc in
/-- The characters of `Z(N) = L ∩ Z_G(N)` that agree with `θ` on `L ∩ Z(G)` are
`[Z(N) : Z(N) ∩ Z(G)]` in number. -/
theorem IsSpecialPair.card_centralizer_character_eqOn_center :
    Nat.card {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
        ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ center G → χ z = θ z} =
      ((center G).subgroupOf L).relIndex ((centralizer (N : Set G)).subgroupOf L) := by
  have := h.finiteIndex_center_subgroupOf_of_le hLN hAc
  set Z := (centralizer (N : Set G)).subgroupOf L
  set C := ((center G).subgroupOf L).subgroupOf Z
  have hZ : ∀ a b : Z, a * b = b * a := fun a b =>
    Subtype.ext (mul_comm_of_isLagrangian hLN hLag a b)
  have e : {χ : Z →* ℂˣ // ∀ z : Z, ((z : L) : G) ∈ center G → χ z = θ z} ≃
      {χ : Z →* ℂˣ // χ.comp C.subtype = θ.comp (Z.subtype.comp C.subtype)} :=
    Equiv.subtypeEquivRight fun χ =>
      ⟨fun hχ => MonoidHom.ext fun c => hχ c (mem_subgroupOf.mp (mem_subgroupOf.mp c.2)),
        fun hχ z hz => DFunLike.congr_fun hχ ⟨z, mem_subgroupOf.mpr (mem_subgroupOf.mpr hz)⟩⟩
  rw [Nat.card_congr e, card_comp_subtype_eq_of_commute hZ C]
  rfl

include h hLN hLag hAc in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (3) and Lemma 3.9 (5): the number
`[Z(N) : Z(N) ∩ Z(G)]` of characters of `Z(N)` agreeing with `θ` on `L ∩ Z(G)` is
`[Z(N) : Z_{Z(N)}(G)] = [N ∩ H : Z_{N ∩ H}(G)]`. -/
theorem IsSpecialPair.card_centralizer_character_eqOn_center_eq :
    Nat.card {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
        ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ center G → χ z = θ z} =
      (center G).relIndex ((center N).map N.subtype) ∧
    Nat.card {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
        ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ center G → χ z = θ z} =
      (center G).relIndex (H ⊓ N) := by
  have e : ((center G).subgroupOf L).relIndex ((centralizer (N : Set G)).subgroupOf L) =
      (center G).relIndex ((center N).map N.subtype) := by
    rw [← inf_subgroupOf_right (centralizer (N : Set G)) L, relIndex_subgroupOf inf_le_right,
      ← subgroupOf_map_subtype, map_subtype_centralizer_subgroupOf hLN hLag]
  rw [h.card_centralizer_character_eqOn_center hLN hLag θ hAc, e]
  exact ⟨rfl, (h.index_sup_eq hAc).1.symm.trans (h.index_sup_eq hAc).2⟩

variable (hAL : A ≤ L) (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))

include h hAc hθ in
/-- Kaplan–Lapid–Zou, proof of Proposition 3.10 (3): if `θ'` and `θ''` are characters of `L`
agreeing with `θ` on `L ∩ Z(G)` and with each other on `Z(N) = L ∩ Z_G(N)`, the Lagrangian
restrictions `π^(θ')` and `π^(θ'')` are isomorphic, by `π n` for some `n ∈ N`. -/
def IsSpecialPair.lagrangianRestrictionEquivOfEqOn {θ' θ'' : L →* ℂˣ}
    (hθ' : ∀ z : L, (z : G) ∈ center G → θ' z = θ z)
    (hθ'' : ∀ z : L, (z : G) ∈ centralizer (N : Set G) → θ'' z = θ' z)
    (π : Representation ℂ G V) :
    (lagrangianRestriction h hLN hLag θ' π).Equiv (lagrangianRestriction h hLN hLag θ'' π) :=
  have := h.normal_of_le hLN hAL
  have hex := (h.exists_conjCharacter_eq_iff_of_isLagrangian hLN hLag θ' θ'' hAL
    (injective_comp_inclusion_of_eqOn_center θ hAL hθ hAc hθ') hAc).mpr hθ''
  lagrangianRestrictionConjEquiv h hLN hLag θ' θ'' hex.choose⁻¹ (N.inv_mem hex.choose_spec.1)
    (by rw [inv_inv]; exact hex.choose_spec.2) π

open scoped Classical in
include hAc hθ in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (3): let `A ≤ L` be central, finite and cyclic and `θ`
injective on `A`, and choose for each character `χ` of `Z(N) = L ∩ Z_G(N)` that agrees with `θ`
on `L ∩ Z(G)` a character `ext χ` of `L` extending it. For every representation `π` of `G` that is
locally-`θ` on `Z_N(G)`, the restriction of `π` to `H` is isomorphic to the direct sum over these
`χ` of the direct sum, over the characters of `L` extending `χ`, of copies of the Lagrangian
restriction `π^(ext χ)`. -/
def restrictLagrangianRestrictionMultiplicityEquiv
    (ext : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
      ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ center G → χ z = θ z} →
        L →* ℂˣ)
    (hext : ∀ χ, (ext χ).comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1)
    (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    Representation.Equiv (π.comp H.subtype)
      (Representation.directSum fun χ : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
          ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ center G → χ z = θ z} =>
        Representation.directSum fun _ : {θ' : L →* ℂˣ //
            θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1} =>
          lagrangianRestriction h hLN hLag (ext χ) π) :=
  ((restrictLagrangianRestrictionEquiv h hLN hLag θ hAc π hπ).trans
    (directSumCongrLeftEquiv _ (centerCharacterSigmaEquiv θ))).trans
    ((directSumEquivOfEquiv fun p =>
      h.lagrangianRestrictionEquivOfEqOn hLN hLag θ hAc hAL hθ
        ((centerCharacterSigmaEquiv θ).symm p).2
        (fun z hz => by
          have hz' : z ∈ (centralizer (N : Set G)).subgroupOf L := mem_subgroupOf.mpr hz
          exact (DFunLike.congr_fun (hext p.1) ⟨z, hz'⟩).trans
            (DFunLike.congr_fun p.2.2 ⟨z, hz'⟩).symm)
        π).trans
      (directSumSigmaEquiv fun χ (_ : {θ' : L →* ℂˣ //
            θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1}) =>
          lagrangianRestriction h hLN hLag (ext χ) π))

open scoped Classical in
include hAc hθ in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (3), with the multiplicity made explicit: in the setting of
`restrictLagrangianRestrictionMultiplicityEquiv`, the restriction of `π` to `H` is isomorphic to
the direct sum over the characters `χ` of `Z(N)` agreeing with `θ` on `L ∩ Z(G)` of
`d = [N : L]` copies of the Lagrangian restriction `π^(ext χ)`. -/
def restrictLagrangianRestrictionFinEquiv
    (ext : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
      ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ center G → χ z = θ z} →
        L →* ℂˣ)
    (hext : ∀ χ, (ext χ).comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1)
    (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    Representation.Equiv (π.comp H.subtype)
      (Representation.directSum fun χ : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
          ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ center G → χ z = θ z} =>
        Representation.directSum fun _ : Fin (L.subgroupOf N).index =>
          lagrangianRestriction h hLN hLag (ext χ) π) :=
  (restrictLagrangianRestrictionMultiplicityEquiv h hLN hLag θ hAc hAL hθ ext hext π hπ).trans
    (directSumEquivOfEquiv fun χ : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
        ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ center G → χ z = θ z} =>
      directSumCongrLeftEquiv (fun _ => lagrangianRestriction h hLN hLag (ext χ) π)
        (@Finite.equivFinOfCardEq _ (h.finite_comp_centralizer_subtype_eq hLN hLag χ.1) _
          (h.card_comp_centralizer_subtype_eq hLN hLag hAc χ.1)))

end Lagrangian

end Langlands.KazhdanPatterson
