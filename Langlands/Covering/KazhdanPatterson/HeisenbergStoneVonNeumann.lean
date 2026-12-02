import Langlands.Covering.KazhdanPatterson.CoinductionIrreducible
import Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries
import Langlands.Covering.KazhdanPatterson.LagrangianSubgroupIndependence
import Langlands.Covering.KazhdanPatterson.SpecialPairCompatibility
import Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof
import Langlands.Representation.Clifford.IrreduciblePullback
import Langlands.Representation.Finite.CharacterCoinduction
import Langlands.Representation.IrreducibleLine
import Langlands.Representation.Twist.Definitions

/-! # The Stone–von Neumann theorem for groups of Heisenberg type

Kaplan–Lapid–Zou, Lemma 3.6 (6) and Remark 3.7, for groups without topology and complex
representations on arbitrary vector spaces. Let `(N, A)` be of Heisenberg type
(`IsHeisenbergType A`), `L` a Lagrangian subgroup of `N` (`IsLagrangian L`) and `θ` a character
of `L` whose restriction to `A` is injective.

* Lemma 3.6 (6), on objects: `τ ↦ Ind_L^N τ[θ]` and the Lagrangian restriction are inverse to
  each other up to isomorphism, between the representations of `Z(N)` that are locally-`θ` on
  `Z(N)` and the representations of `N` that are locally-`θ` on `Z(N)`. This is the case
  `(H, N) = (Z(N), N)` of the Lagrangian induction for special pairs.
* The Stone–von Neumann representation `Ind_L^N θ` (the coinduction of `θ`) is irreducible,
  `Z(N)` acts on it through `θ`, and every irreducible representation of `N` on which `Z(N)` acts
  through `θ` is isomorphic to it. Hence, up to isomorphism, it does not depend on `L` and depends
  on `θ` only through the restriction of `θ` to `Z(N)`.

For a general special pair `(H, N)`, the lemma
`lagrangianExtension_inclusion_left_of_centralCharacterCompatible` shows that `L` acts on the
Lagrangian extension `τ[θ]` through `θ` when `L ∩ H` acts on `τ` through `θ`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup Representation Langlands.Clifford Langlands.Weil.InductionSemisimplicity

universe u uG uV

section Extension

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- If `L ∩ H` acts on `τ` through `θ`, then `L` acts on the Lagrangian extension `τ[θ]` through
`θ`. -/
theorem lagrangianExtension_inclusion_left_of_centralCharacterCompatible
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible L H θ τ)
    (hc : CentralCharacterCompatible L H θ τ) (l : L) (v : V) :
    lagrangianExtension h hLN hLag θ τ hτ (Subgroup.inclusion le_sup_left l) v =
      (θ l : ℂ) • v := by
  have hext : lagrangianExtension h hLN hLag θ τ hτ =
      centralCharacterExtension L H (h.le_centralizer_of_le hLN) θ τ hc :=
    (centralCharacterExtension_eq_locallyCharacterExtension L H (h.le_centralizer_of_le hLN)
      (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
      (fun z => h.pow_index_mem z) θ τ hc).symm
  rw [hext]
  exact centralCharacterExtension_inclusion_left L H (h.le_centralizer_of_le hLN) θ τ hc l v

end Extension

section Heisenberg

variable {N : Type u} [Group N]

/-- A Lagrangian subgroup `L` of `N` is Lagrangian in `⊤`, the form in which `N` enters the
special pair `(Z(N), N)`. -/
theorem IsLagrangian.subgroupOf_top {L : Subgroup N} (hL : IsLagrangian L) :
    IsLagrangian (L.subgroupOf (⊤ : Subgroup N)) := by
  have hL' : centralizer (L : Set N) = L := hL
  change centralizer ((L.subgroupOf ⊤ : Subgroup (⊤ : Subgroup N)) : Set (⊤ : Subgroup N)) =
    L.subgroupOf ⊤
  ext x
  rw [mem_centralizer_iff, mem_subgroupOf]
  constructor
  · intro hx
    rw [← hL', mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val (hx ⟨y, mem_top y⟩ (mem_subgroupOf.mpr hy))
  · intro hx y hy
    rw [← hL', mem_centralizer_iff] at hx
    exact Subtype.ext (hx y (mem_subgroupOf.mp hy))

/-- A Lagrangian subgroup `L` contains the centre, so `L ⊔ Z(N) = L`. -/
theorem IsLagrangian.sup_center_eq {L : Subgroup N} (hL : IsLagrangian L) : L ⊔ center N = L :=
  sup_eq_left.mpr hL.center_le

variable {A : Subgroup N} (hN : IsHeisenbergType A) {L : Subgroup N} (hLag : IsLagrangian L)
include hN hLag

/-- `A ≤ Z(N) ≤ L`. -/
theorem IsHeisenbergType.le_of_isLagrangian : A ≤ L :=
  hN.le_center.trans hLag.center_le

variable (θ : L →* ℂˣ)
  (hθ : Function.Injective (θ.comp (Subgroup.inclusion (hN.le_of_isLagrangian hLag))))
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include hθ

/-- Kaplan–Lapid–Zou, Lemma 3.6 (6), on objects: for a representation `τ` of `Z(N)` that is
locally-`θ` on `Z(N)`, the Lagrangian restriction of `Ind_{L Z(N)}^N τ[θ]` is isomorphic to `τ`
(here `L Z(N) = L`, `IsLagrangian.sup_center_eq`). The case `(H, N) = (Z(N), N)` of
`lagrangianRestrictionInductionEquiv`. -/
def heisenbergRestrictionInductionEquiv (τ : Representation ℂ (center N) V)
    (hτ : LocallyCharacterCompatible L (center N) θ τ) :
    Representation.Equiv
      (lagrangianRestriction hN.isSpecialPair le_top hLag.subgroupOf_top θ
        (lagrangianInduction hN.isSpecialPair le_top hLag.subgroupOf_top θ τ hτ)) τ :=
  lagrangianRestrictionInductionEquiv hN.isSpecialPair le_top hLag.subgroupOf_top θ
    (hN.le_of_isLagrangian hLag) hθ τ hτ

omit hN hθ in
/-- Local `θ`-ness of a representation of `N` on `Z(N)` is local `θ`-ness on `⊤ ⊓ Z(N)`, the form
of `Z_N(G)` for the special pair `(Z(N), N)`. -/
theorem isLocallyCharacter_top_inf_center (π : Representation ℂ N V)
    (hπ : IsLocallyCharacter π (center N).subtype (θ.comp (Subgroup.inclusion hLag.center_le))) :
    IsLocallyCharacter π ((⊤ : Subgroup N) ⊓ center N).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag.subgroupOf_top))) :=
  fun v => by
    obtain ⟨m, hm⟩ := hπ v
    exact ⟨m, fun y => hm ⟨y, y.2.2⟩⟩

/-- Kaplan–Lapid–Zou, Lemma 3.6 (6), on objects: a representation `π` of `N` that is locally-`θ`
on `Z(N)` is isomorphic to `Ind_{L Z(N)}^N τ[θ]` for its Lagrangian restriction `τ` (here
`L Z(N) = L`). The case `(H, N) = (Z(N), N)` of `lagrangianInductionRestrictionEquiv`. -/
def heisenbergInductionRestrictionEquiv (π : Representation ℂ N V)
    (hπ : IsLocallyCharacter π (center N).subtype (θ.comp (Subgroup.inclusion hLag.center_le))) :
    Representation.Equiv π
      (lagrangianInduction hN.isSpecialPair le_top hLag.subgroupOf_top θ
        (lagrangianRestriction hN.isSpecialPair le_top hLag.subgroupOf_top θ π)
        (locallyCharacterCompatible_lagrangianRestriction hN.isSpecialPair le_top
          hLag.subgroupOf_top θ π)) :=
  haveI := hN.isCyclic
  haveI := hN.finite
  lagrangianInductionRestrictionEquiv hN.isSpecialPair le_top hLag.subgroupOf_top θ
    (hN.le_of_isLagrangian hLag) hθ hN.le_center π
    (isLocallyCharacter_top_inf_center hLag θ π hπ)

omit hN hLag hθ

/-- The Stone–von Neumann representation `Ind_L^N θ`: the coinduction of the character `θ` of
`L` to `N`, the Library's `Langlands.FiniteRep.characterCoind L θ`. -/
abbrev stoneVonNeumannRepresentation (L : Subgroup N) (θ : L →* ℂˣ) :
    Representation ℂ N (coindV L.subtype (characterRepresentation θ)) :=
  Langlands.FiniteRep.characterCoind L θ

/-- A central element of `N` lying in `L` acts on `Ind_L^N θ` through `θ`. -/
theorem stoneVonNeumannRepresentation_apply_of_mem_center {z : N} (hz : z ∈ center N)
    (hzL : z ∈ L) (f : coindV L.subtype (characterRepresentation θ)) :
    stoneVonNeumannRepresentation L θ z f = (θ ⟨z, hzL⟩ : ℂ) • f := by
  apply Subtype.ext
  funext y
  change f.1 (y * z) = (θ ⟨z, hzL⟩ : ℂ) • f.1 y
  rw [mem_center_iff.mp hz y]
  exact f.2 ⟨z, hzL⟩ y

include hN hLag hθ

/-- For `(N, A)` of Heisenberg type, `L` Lagrangian and `θ` injective on `A`, the Stone–von
Neumann representation `Ind_L^N θ` is irreducible (Mackey's criterion: the conjugate of `θ` by
`x ∉ L` differs from `θ`, since `N_θ = Z_N(L) = L` by Kaplan–Lapid–Zou, Lemma 3.6 (4)). -/
theorem isIrreducible_stoneVonNeumannRepresentation :
    (stoneVonNeumannRepresentation L θ).IsIrreducible := by
  have := hN.isSpecialPair.normal_of_le le_top (hN.le_of_isLagrangian hLag)
  have := hN.isSpecialPair.finiteIndex
  have : L.FiniteIndex := Subgroup.finiteIndex_of_le hLag.center_le
  refine isIrreducible_coind_of_conjugatesDisjoint
    ((characterRepresentation θ).isIrreducible_of_complex_finrank_eq_one
      (Module.finrank_self ℂ)) ?_
  intro x hx T
  by_contra hT
  have hT1 : T 1 ≠ 0 := fun h1 => hT (IntertwiningMap.ext (LinearMap.ext_ring h1))
  apply hx
  have hstab : x ∈ characterStabilizer L θ := by
    rw [mem_characterStabilizer]
    refine MonoidHom.ext fun y => ?_
    have h := IntertwiningMap.isIntertwining _ _ T y 1
    change T ((θ (conjugateInclusion L L le_rfl x y) : ℂ) • 1) =
      (θ (Subgroup.inclusion le_rfl y) : ℂ) • T 1 at h
    rw [map_smul, smul_eq_mul, smul_eq_mul] at h
    have h' := mul_right_cancel₀ hT1 h
    rw [conjCharacter_apply]
    apply Units.ext
    have e1 : MulAut.conjNormal x y = conjugateInclusion L L le_rfl x y :=
      Subtype.ext (by rw [MulAut.conjNormal_apply]; rfl)
    rw [e1, h']
    rfl
  have hL' : centralizer (L : Set N) = L := hLag
  rwa [characterStabilizer_eq_centralizer (fun a b _ => hN.commutator_mem a b)
    (hN.le_of_isLagrangian hLag) θ hθ, hL'] at hstab

/-- **Stone–von Neumann** for groups of Heisenberg type (derived from Kaplan–Lapid–Zou,
Lemma 3.6 (6) and Remark 3.7): for `(N, A)` of Heisenberg type, `L` Lagrangian and `θ` injective
on `A`, every irreducible representation of `N` on which `Z(N)` acts through `θ` is isomorphic to
`Ind_L^N θ`. -/
theorem nonempty_equiv_stoneVonNeumannRepresentation (π : Representation ℂ N V)
    (hπi : π.IsIrreducible)
    (hπ : ∀ (z : N) (hz : z ∈ center N) (v : V), π z v = (θ ⟨z, hLag.center_le hz⟩ : ℂ) • v) :
    Nonempty (π.Equiv (stoneVonNeumannRepresentation L θ)) := by
  have hloc : IsLocallyCharacter π (center N).subtype
      (θ.comp (Subgroup.inclusion hLag.center_le)) := fun v =>
    ⟨1, fun y => by
      rw [pow_one, LinearMap.sub_apply, Module.algebraMap_end_apply]
      exact sub_eq_zero.mpr (hπ y y.2 v)⟩
  let e := heisenbergInductionRestrictionEquiv hN hLag θ hθ π hloc
  set τ := lagrangianRestriction hN.isSpecialPair le_top hLag.subgroupOf_top θ π with hτdef
  set hτ := locallyCharacterCompatible_lagrangianRestriction hN.isSpecialPair le_top
    hLag.subgroupOf_top θ π
  have hc : CentralCharacterCompatible L (center N) θ τ := fun z hz v =>
    Subtype.ext (hπ z hz v)
  have hσ := lagrangianExtension_inclusion_left_of_centralCharacterCompatible
    hN.isSpecialPair le_top hLag.subgroupOf_top θ τ hτ hc
  have hV : Nontrivial V := Langlands.CuspidalSupport.nontrivial_of_isIrreducible π (hρ := hπi)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hev : e v ≠ 0 := fun h0 => hv (by rw [← e.symm_apply_apply v, h0, map_zero])
  obtain ⟨y, hy⟩ : ∃ y : N, (e v).1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hev (Subtype.ext (funext hcon))
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_ne_zero ℂ hy
  have he : ∀ (g : N) (w : V) (x : N), (e (π g w)).1 x = (e w).1 (x * g) := fun g w x =>
    congrArg (fun f => f.1 x) (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g w)
  -- the `L`-equivariant component `w ↦ (e w)(1)`: evaluation at one after restricting `e` to
  -- `L ⊔ Z(N)`, then restricted to `L`
  let E := restrictIntertwining (Subgroup.inclusion (le_sup_left : L ≤ L ⊔ center N))
    (IntertwiningMap.comp
      (evaluationOne (L ⊔ center N)
        (lagrangianExtension hN.isSpecialPair le_top hLag.subgroupOf_top θ τ hτ))
      (restrictIntertwining (L ⊔ center N).subtype e.toIntertwiningMap))
  let P : IntertwiningMap (π.comp L.subtype) (characterRepresentation θ) :=
    (u ∘ₗ E.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ fun l w => by
      refine (congrArg u (IntertwiningMap.isIntertwining _ _ E l w)).trans ?_
      change u (lagrangianExtension hN.isSpecialPair le_top hLag.subgroupOf_top θ τ hτ
        (Subgroup.inclusion le_sup_left l) (E w)) = (θ l : ℂ) • u (E w)
      rw [hσ, map_smul]
  have hP : P ≠ 0 := by
    intro h0
    apply hu
    have h1 : P (π y v) = 0 := by rw [h0]; rfl
    change u ((e (π y v)).1 1) = 0 at h1
    rwa [he, one_mul] at h1
  exact Langlands.FiniteRepresentation.SplitDegree.nonempty_equiv_of_ne_zero π _ hπi
    (isIrreducible_stoneVonNeumannRepresentation hN hLag θ hθ) (coindLift L π P)
    (coindLift_ne_zero L hP)

omit hN hθ in
/-- The one-dimensional representation of `Z(N)` afforded by the restriction of `θ` is
locally-`θ` on `L ∩ Z(N) = Z(N)`, with exponent one. -/
theorem locallyCharacterCompatible_characterRepresentation_center :
    LocallyCharacterCompatible L (center N) θ
      (characterRepresentation (θ.comp (Subgroup.inclusion hLag.center_le))) := fun v =>
  ⟨1, fun z hz => by
    rw [pow_one, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]
    rfl⟩

omit hθ in
/-- The Stone–von Neumann representation as a Lagrangian induction: for a one-dimensional
representation `τ` of `Z(N)` on which `Z(N)` acts through `θ`, `Ind_{L Z(N)}^N τ[θ] ≅ Ind_L^N θ`,
because `L Z(N) = L` (`IsLagrangian.sup_center_eq`) and `L` acts on `τ[θ]` through `θ`
(`lagrangianExtension_inclusion_left_of_centralCharacterCompatible`). -/
def lagrangianInductionEquivStoneVonNeumann (τ : Representation ℂ (center N) ℂ)
    (hτ : LocallyCharacterCompatible L (center N) θ τ)
    (hc : CentralCharacterCompatible L (center N) θ τ) :
    (lagrangianInduction hN.isSpecialPair le_top hLag.subgroupOf_top θ τ hτ).Equiv
      (stoneVonNeumannRepresentation L θ) :=
  (coindEquivOfEq hLag.sup_center_eq _).trans
    (Clifford.coindEquivOfEquiv _ (equivOfRepresentationEq (MonoidHom.ext fun l =>
      LinearMap.ext fun v =>
        lagrangianExtension_inclusion_left_of_centralCharacterCompatible hN.isSpecialPair le_top
          hLag.subgroupOf_top θ τ hτ hc l v)))

/-- The Stone–von Neumann representation depends, up to isomorphism, only on the restriction of
the character to `Z(N)`: for `(N, A)` of Heisenberg type, Lagrangian subgroups `L`, `L'` and
characters `θ`, `θ'` of them agreeing on `Z(N)`, with `θ` injective on `A`,
`Ind_{L'}^N θ' ≅ Ind_L^N θ`. Both are Lagrangian inductions of the one-dimensional representation
of `Z(N)` afforded by `θ` (`lagrangianInductionEquivStoneVonNeumann`), which the Library's
`lagrangianInductionEquivOfIsLagrangian` identifies. -/
theorem nonempty_equiv_stoneVonNeumannRepresentation_of_isLagrangian {L' : Subgroup N}
    (hLag' : IsLagrangian L') (θ' : L' →* ℂˣ)
    (hθθ' : ∀ (z : N) (hz : z ∈ center N),
      θ' ⟨z, hLag'.center_le hz⟩ = θ ⟨z, hLag.center_le hz⟩) :
    Nonempty ((stoneVonNeumannRepresentation L' θ').Equiv (stoneVonNeumannRepresentation L θ)) := by
  have := hN.isCyclic
  have := hN.finite
  have hθθ'' : ∀ (x : N) (hx : x ∈ L) (hx' : x ∈ L'),
      x ∈ centralizer ((⊤ : Subgroup N) : Set N) → θ' ⟨x, hx'⟩ = θ ⟨x, hx⟩ :=
    fun x _ _ hx => hθθ' x (mem_center_iff.mpr fun g => hx g (mem_top g))
  let τ := characterRepresentation (θ.comp (Subgroup.inclusion hLag.center_le))
  have hτ := locallyCharacterCompatible_characterRepresentation_center hLag θ
  have hτ' := hN.isSpecialPair.locallyCharacterCompatible_of_isLagrangian hLag.subgroupOf_top
    le_top θ θ' hθθ'' hτ
  have hc : CentralCharacterCompatible L (center N) θ τ := fun _ _ _ => rfl
  have hc' : CentralCharacterCompatible L' (center N) θ' τ := fun z hz v => by
    change (θ ⟨(z : N), hLag.center_le hz⟩ : ℂ) • v = (θ' z : ℂ) • v
    rw [← hθθ' z hz]
  let e := lagrangianInductionEquivOfIsLagrangian hN.isSpecialPair le_top hLag.subgroupOf_top
    le_top hLag'.subgroupOf_top θ θ' hN.le_center (hN.le_of_isLagrangian hLag) hθ hθθ'' τ hτ
  exact ⟨(lagrangianInductionEquivStoneVonNeumann hN hLag' θ' τ hτ' hc').symm.trans
    (e.symm.trans (lagrangianInductionEquivStoneVonNeumann hN hLag θ τ hτ hc))⟩

end Heisenberg

end Langlands.KazhdanPatterson
