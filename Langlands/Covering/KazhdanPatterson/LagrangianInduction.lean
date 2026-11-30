import Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition

/-! # Lagrangian induction for a special pair

Kaplan–Lapid–Zou, Proposition 3.10 (1) and its proof: for a special pair `(H, N)` with kernel
`A`, a Lagrangian subgroup `L` of `N` containing `A` and a character `θ` of `L` that is injective
on `A`, the Lagrangian induction `τ ↦ Ind_{LH}^G τ[θ]` (coinduction) and the Lagrangian
restriction `π ↦ π^(θ)|_H` are inverse to each other up to isomorphism, on objects, between the
representations of `H` that are locally-`θ` on `L ∩ H = N ∩ H` and the representations of `G`
that are locally-`χ` on `Z_N(G)` for the restriction `χ` of `θ`. The isomorphism `π ≅ LI (LR π)`
and the local `χ`-ness of `LI τ` also assume `A` central, finite and cyclic. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uV

section Equivalences

variable {k : Type*} [CommSemiring k] {K K' : Type*} [Monoid K] [Monoid K'] {V W : Type*}
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- An equivalence `ρ ≃ σ` of representations of `K` is an equivalence of the restrictions
along `j : K' →* K`, followed by an identification of `σ ∘ j` with `τ`. -/
def equivCompOfEq {ρ : Representation k K V} {σ : Representation k K W}
    (φ : Representation.Equiv ρ σ) (j : K' →* K) (τ : Representation k K' W)
    (hτ : ∀ x, σ (j x) = τ x) : Representation.Equiv (ρ.comp j) τ :=
  Representation.Equiv.mk φ.toLinearEquiv fun x => by
    rw [← hτ x]
    exact φ.isIntertwining' (j x)

end Equivalences

section Lagrangian

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N))

include hLN hLag

/-- A Lagrangian subgroup `L` of `N` is commutative. -/
theorem le_centralizer_self_of_isLagrangian : L ≤ centralizer (L : Set G) := by
  intro x hx y hy
  have hx' : (⟨x, hLN hx⟩ : N) ∈ centralizer ((L.subgroupOf N : Subgroup N) : Set N) :=
    hLag.le_centralizer (mem_subgroupOf.mpr hx)
  exact congrArg Subtype.val (hx' ⟨y, hLN hy⟩ (mem_subgroupOf.mpr hy))

omit hLN in
/-- `Z(N) ≤ L`, read in `G`. -/
theorem mem_of_mem_center_of_isLagrangian {x : G} (hxN : x ∈ N)
    (hx : ∀ n ∈ N, n * x = x * n) : x ∈ L := by
  have hc : (⟨x, hxN⟩ : N) ∈ center N :=
    Subgroup.mem_center_iff.mpr fun n => Subtype.ext (hx n n.2)
  exact mem_subgroupOf.mp (hLag.center_le hc)

/-- `Z_N(L) = L`, read in `G`: `N ∩ Z_G(L) = L`. -/
theorem inf_centralizer_eq_of_isLagrangian : N ⊓ centralizer (L : Set G) = L := by
  refine le_antisymm (fun x hx => ?_) fun _ hx =>
    ⟨hLN hx, le_centralizer_self_of_isLagrangian hLN hLag hx⟩
  have hc : (⟨x, hx.1⟩ : N) ∈ centralizer ((L.subgroupOf N : Subgroup N) : Set N) :=
    fun y hy => Subtype.ext (hx.2 y (mem_subgroupOf.mp hy))
  have hLag' : centralizer ((L.subgroupOf N : Subgroup N) : Set N) = L.subgroupOf N := hLag
  rw [hLag'] at hc
  exact mem_subgroupOf.mp hc

omit hLN in
/-- `Z_N(G) ≤ L`. -/
theorem inf_center_le_of_isLagrangian : N ⊓ center G ≤ L := fun _ hx =>
  mem_of_mem_center_of_isLagrangian hLag hx.1 fun n _ =>
    (Subgroup.mem_center_iff.mp hx.2 n)

/-- `L ∩ Z(G) = N ∩ Z(G)`. -/
theorem inf_center_eq_of_isLagrangian : L ⊓ center G = N ⊓ center G :=
  le_antisymm (inf_le_inf_right _ hLN) fun _ hx =>
    ⟨inf_center_le_of_isLagrangian hLag hx, hx.2⟩

include h

omit hLN in
/-- `N ∩ H ≤ L` (Kaplan–Lapid–Zou, Lemma 3.9 (1): `N ∩ H` is central in `N`). -/
theorem IsSpecialPair.inf_le_of_isLagrangian : H ⊓ N ≤ L := fun _ hx =>
  mem_of_mem_center_of_isLagrangian hLag hx.2 fun n hn =>
    h.inf_le_centralizer_right hx n hn

/-- `L ∩ H = N ∩ H`. -/
theorem IsSpecialPair.inf_eq_of_isLagrangian : L ⊓ H = N ⊓ H :=
  le_antisymm (inf_le_inf_right _ hLN) fun _ hx =>
    ⟨h.inf_le_of_isLagrangian hLag ⟨hx.2, hx.1⟩, hx.2⟩

omit hLN in
/-- For `A` central, `A ≤ L`. -/
theorem IsSpecialPair.le_of_isLagrangian (hAc : A ≤ center G) : A ≤ L := fun _ ha =>
  mem_of_mem_center_of_isLagrangian hLag (h.le_right ha) fun n _ =>
    Subgroup.mem_center_iff.mp (hAc ha) n

/-- Kaplan–Lapid–Zou, proof of Proposition 3.10, with Lemma 3.9 (5), (3.9a):
`Z_G(L) = Z_N(L) H = LH`. -/
theorem IsSpecialPair.centralizer_eq_sup_of_isLagrangian :
    centralizer (L : Set G) = L ⊔ H := by
  rw [h.centralizer_eq (h.inf_le_of_isLagrangian hLag) hLN,
    inf_centralizer_eq_of_isLagrangian hLN hLag]

omit hLag in
/-- `L` centralizes `H`. -/
theorem IsSpecialPair.le_centralizer_of_le : L ≤ centralizer (H : Set G) :=
  hLN.trans h.le_centralizer

/-- `L` lies in the centre of `LH`. -/
theorem IsSpecialPair.le_centralizer_sup_of_isLagrangian :
    L ≤ centralizer ((L ⊔ H : Subgroup G) : Set G) :=
  Subgroup.le_centralizer_iff.mpr (sup_le (le_centralizer_self_of_isLagrangian hLN hLag)
    (Subgroup.le_centralizer_iff.mp (h.le_centralizer_of_le hLN)))

end Lagrangian

section Exponent

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
include h

/-- The index of `H` is not zero. -/
theorem IsSpecialPair.index_ne_zero : H.index ≠ 0 := by
  have := h.finiteIndex
  exact FiniteIndex.index_ne_zero

/-- The `[G : H]`-th power of every element lies in `H`. -/
theorem IsSpecialPair.pow_index_mem (g : G) : g ^ H.index ∈ H := by
  have := h.normal
  exact Subgroup.pow_index_mem H g

/-- `LH` has finite index. -/
theorem IsSpecialPair.finiteIndex_sup (L : Subgroup G) : (L ⊔ H).FiniteIndex := by
  have := h.finiteIndex
  exact Subgroup.finiteIndex_of_le le_sup_right

end Exponent

section Induction

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The extension `τ[θ]` of Kaplan–Lapid–Zou Lemma 3.4 from `H` to `LH`, with exponent
`[G : H]`. -/
def lagrangianExtension (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible L H θ τ) :
    Representation ℂ (L ⊔ H : Subgroup G) V :=
  locallyCharacterExtension L H (h.le_centralizer_of_le hLN)
    (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
    (fun z => h.pow_index_mem z) θ τ hτ

/-- On `H`, `τ[θ]` is `τ`. -/
@[simp]
theorem lagrangianExtension_inclusion_right (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) (x : H) :
    lagrangianExtension h hLN hLag θ τ hτ (Subgroup.inclusion le_sup_right x) = τ x :=
  locallyCharacterExtension_inclusion_right L H (h.le_centralizer_of_le hLN)
    (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
    (fun z => h.pow_index_mem z) θ τ hτ x

/-- `τ[θ]` is locally-`θ` on `L`. -/
theorem isLocallyCharacter_lagrangianExtension (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    IsLocallyCharacter (lagrangianExtension h hLN hLag θ τ hτ) (Subgroup.inclusion le_sup_left)
      θ :=
  isLocallyCharacter_locallyCharacterExtension L H (h.le_centralizer_of_le hLN)
    (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
    (fun z => h.pow_index_mem z) θ τ hτ

/-- Kaplan–Lapid–Zou, proof of Proposition 3.10: Lagrangian induction
`LI τ = Ind_{LH}^G τ[θ]`. -/
def lagrangianInduction (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible L H θ τ) :
    Representation ℂ G
      (Representation.coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)) :=
  (lagrangianExtension h hLN hLag θ τ hτ).coind (L ⊔ H).subtype

/-- Lagrangian restriction: the `θ`-part of a representation of `G` along `L`, as a
representation of `H`. -/
def lagrangianRestriction (π : Representation ℂ G V) :
    Representation ℂ H (restrictCharacterPart (L ⊔ H) L
      (h.le_centralizer_sup_of_isLagrangian hLN hLag) θ π).toSubmodule :=
  (restrictCharacterPart (L ⊔ H) L (h.le_centralizer_sup_of_isLagrangian hLN hLag) θ
    π).toRepresentation.comp (Subgroup.inclusion le_sup_right)

include hLN in
/-- Local `θ`-ness on `L ∩ H` is local `ψ`-ness on `N ∩ H` for the restriction `ψ` of `θ`. -/
theorem IsSpecialPair.locallyCharacterCompatible_iff (τ : Representation ℂ H V) :
    LocallyCharacterCompatible L H θ τ ↔
      IsLocallyCharacter τ (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))
        (θ.comp (Subgroup.inclusion (h.inf_le_of_isLagrangian hLag))) := by
  constructor
  · intro hτ v
    obtain ⟨m, hm⟩ := hτ v
    exact ⟨m, fun y => hm ⟨y, h.inf_le_of_isLagrangian hLag y.2⟩ y.2.1⟩
  · intro hτ v
    obtain ⟨m, hm⟩ := hτ v
    exact ⟨m, fun z hz => hm ⟨z, hz, hLN z.2⟩⟩

include hLN in
/-- Local `χ`-ness on `Z_N(G)` does not depend on writing `Z_N(G)` as `L ∩ Z(G)`. -/
theorem isLocallyCharacter_center_iff (π : Representation ℂ G V) :
    IsLocallyCharacter π (L ⊓ center G).subtype (θ.comp (Subgroup.inclusion inf_le_left)) ↔
      IsLocallyCharacter π (N ⊓ center G).subtype
        (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag))) := by
  constructor
  · intro hπ v
    obtain ⟨m, hm⟩ := hπ v
    exact ⟨m, fun y => hm ⟨y, inf_center_le_of_isLagrangian hLag y.2, y.2.2⟩⟩
  · intro hπ v
    obtain ⟨m, hm⟩ := hπ v
    exact ⟨m, fun y => hm ⟨y, hLN y.2.1, y.2.2⟩⟩

/-- Lagrangian restriction lands in the representations of `H` that are locally-`θ` on
`L ∩ H`. -/
theorem locallyCharacterCompatible_lagrangianRestriction (π : Representation ℂ G V) :
    LocallyCharacterCompatible L H θ (lagrangianRestriction h hLN hLag θ π) :=
  locallyCharacterCompatible_of_isLocallyCharacter _
    (isLocallyCharacter_restrictCharacterPart (h.le_centralizer_sup_of_isLagrangian hLN hLag)
      le_sup_left π)

variable (hAL : A ≤ L) (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))

include h hLN hLag hθ in
/-- Kaplan–Lapid–Zou, proof of Proposition 3.10: for a normal Lagrangian subgroup `L` of `N`
containing `A` and a character `θ` of `L` injective on `A`, `G_θ = Z_G(L) = LH`. -/
theorem IsSpecialPair.characterStabilizer_eq_sup [L.Normal] :
    characterStabilizer L θ = L ⊔ H := by
  rw [h.characterStabilizer_eq_centralizer hLN hAL θ hθ,
    h.centralizer_eq_sup_of_isLagrangian hLN hLag]

include hθ in
/-- Kaplan–Lapid–Zou Proposition 3.10 (1): the Lagrangian restriction of the Lagrangian
induction of `τ` is isomorphic to `τ`. -/
def lagrangianRestrictionInductionEquiv (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    Representation.Equiv
      (lagrangianRestriction h hLN hLag θ (lagrangianInduction h hLN hLag θ τ hτ)) τ :=
  have := h.normal_of_le hLN hAL
  equivCompOfEq
    (characterPartCoindEquiv (L ⊔ H) le_sup_left (h.le_centralizer_sup_of_isLagrangian hLN hLag)
      (h.characterStabilizer_eq_sup hLN hLag θ hAL hθ).le (lagrangianExtension h hLN hLag θ τ hτ)
      (isLocallyCharacter_lagrangianExtension h hLN hLag θ τ hτ))
    (Subgroup.inclusion le_sup_right) τ (lagrangianExtension_inclusion_right h hLN hLag θ τ hτ)

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include hAc hθ in
/-- Kaplan–Lapid–Zou Proposition 3.10 (1): the Lagrangian induction of a representation of `H`
that is locally-`θ` on `L ∩ H` is locally-`χ` on `Z_N(G)`, for the restriction `χ` of `θ`. -/
theorem isLocallyCharacter_lagrangianInduction (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    IsLocallyCharacter (lagrangianInduction h hLN hLag θ τ hτ) (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag))) := by
  have := h.normal_of_le hLN hAL
  have := h.finiteIndex_sup L
  refine (isLocallyCharacter_center_iff hLN hLag θ _).mp
    ((h.isLocallyCharacterOrbit_iff hAc hLN hAL θ hθ _).mp ?_)
  exact isLocallyCharacterOrbit_coind (L ⊔ H) le_sup_left θ _
    (isLocallyCharacter_lagrangianExtension h hLN hLag θ τ hτ)

include hAc hθ in
/-- Kaplan–Lapid–Zou Proposition 3.10 (1): a representation of `G` that is locally-`χ` on
`Z_N(G)` is isomorphic to the Lagrangian induction of its Lagrangian restriction. -/
def lagrangianInductionRestrictionEquiv (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    Representation.Equiv π (lagrangianInduction h hLN hLag θ (lagrangianRestriction h hLN hLag θ π)
      (locallyCharacterCompatible_lagrangianRestriction h hLN hLag θ π)) :=
  have := h.normal_of_le hLN hAL
  have := h.finiteIndex_sup L
  have hO : IsLocallyCharacterOrbit π θ :=
    (h.isLocallyCharacterOrbit_iff hAc hLN hAL θ hθ π).mpr
      ((isLocallyCharacter_center_iff hLN hLag θ π).mpr hπ)
  (coindCharacterPartEquiv (L ⊔ H) le_sup_left
      (h.le_centralizer_sup_of_isLagrangian hLN hLag)
      (h.characterStabilizer_eq_sup hLN hLag θ hAL hθ).le hO).trans
    (Clifford.coindEquivOfEquiv _ (equivOfRepresentationEq
      (eq_locallyCharacterExtension_restriction _ _ _ _ _ _ θ _
        (isLocallyCharacter_restrictCharacterPart
          (h.le_centralizer_sup_of_isLagrangian hLN hLag) le_sup_left π))))

end Induction

end Langlands.KazhdanPatterson
