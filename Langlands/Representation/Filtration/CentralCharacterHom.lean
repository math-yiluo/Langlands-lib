import Langlands.Representation.Filtration.CentralCharacterSplitting

/-!
# Intertwiners out of a filtration with distinct central characters

Let `A` be a representation of a group `G` over an infinite field `k`, with a finite filtration
whose successive quotients have pairwise distinct central characters `χ i`, and let `π` be a
representation on which the centre of `G` acts through a character `ω`. By
`splitting_of_distinct_centralCharacters`, `A` is the direct sum of its central character
spaces for the `χ i`, and the `i`-th of them is isomorphic to the `i`-th successive quotient.
An intertwiner `A → π` vanishes on the central character space of every character other than
`ω`. Hence:

* if `ω` is none of the `χ i`, every intertwiner `A → π` is zero
  (`intertwiningMap_eq_zero_of_forall_ne`);
* if `ω = χ i`, restriction identifies the intertwiners `A → π` with the intertwiners from the
  `i`-th successive quotient to `π` (`rank_intertwiningMap_eq_graded`), the inverse being
  composition with the projection onto the central character space of `χ i` along the sum of
  the others.
-/

noncomputable section

namespace Langlands.CentralCharacterSplitting

universe uK uG uV uV' uW

variable {k : Type uK} [Field k] {G : Type uG} [Group G]
  {W : Type uW} [AddCommGroup W] [Module k W] {π : Representation k G W}
  {ω : Subgroup.center G →* kˣ}

/-- Composition with an equivariant linear equivalence on the source. -/
def intertwiningMapCongrLeft {V : Type uV} {V' : Type uV'} [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] {ρ : Representation k G V} {ρ' : Representation k G V'}
    (e : ρ.Equiv ρ') :
    ρ.IntertwiningMap π ≃ₗ[k] ρ'.IntertwiningMap π where
  toFun f := f.comp e.symm.toIntertwiningMap
  invFun f := f.comp e.toIntertwiningMap
  left_inv f := by
    ext v
    change f (e.symm (e v)) = f v
    rw [Representation.Equiv.symm_apply_apply]
  right_inv f := by
    ext v
    change f (e (e.symm v)) = f v
    rw [Representation.Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Vanishing

variable {V : Type uV} [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- An intertwiner into a representation with central character `ω` kills the central
character space of every character `χ ≠ ω`. -/
theorem intertwiningMap_apply_eq_zero
    (hπ : ∀ (z : Subgroup.center G) (w : W), π (z : G) w = (ω z : k) • w)
    (f : ρ.IntertwiningMap π) {χ : Subgroup.center G →* kˣ} (hχ : χ ≠ ω) {v : V}
    (hv : v ∈ centralCharacterSpace ρ χ 1) : f v = 0 := by
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hχ
  have h := Representation.IntertwiningMap.isIntertwining ρ π f (z : G) v
  rw [(mem_centralCharacterSpace_one ρ χ v).mp hv z, map_smul, hπ] at h
  have h' : ((χ z : k) - (ω z : k)) • f v = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr fun he => hz (Units.ext he))

end Vanishing

variable [Infinite k] {A : Rep.{uV} k G} {n : ℕ} (s : ObjectRepFiltration A n)
  (χ : Fin n → Subgroup.center G →* kˣ) (hχ : Function.Injective χ)
  (hgr : ∀ (i : Fin n) (z : Subgroup.center G) (v : s.gradedRepresentation i),
    (s.gradedRepresentation i).ρ (z : G) v = (χ i z : k) • v)
  (hπ : ∀ (z : Subgroup.center G) (w : W), π (z : G) w = (ω z : k) • w)

/-- The central character spaces, as submodules. -/
abbrev centralSpace (A : Rep.{uV} k G) {n : ℕ} (χ : Fin n → Subgroup.center G →* kˣ)
    (j : Fin n) : Submodule k A :=
  (centralCharacterSpace A.ρ (χ j) 1).toSubmodule

include hχ hgr in
theorem iSup_centralSpace_eq_top : ⨆ j, centralSpace A χ j = ⊤ := by
  have h := congrArg Subrepresentation.toSubmodule (iSup_centralCharacterSpace_eq_top s χ hχ hgr)
  rw [Langlands.Subrepresentation.toSubmodule_iSup] at h
  exact h

include hχ hgr hπ in
/-- If `ω` is none of the central characters of the successive quotients, every intertwiner
`A → π` is zero. -/
theorem intertwiningMap_eq_zero_of_forall_ne (h : ∀ i, χ i ≠ ω) (f : A.ρ.IntertwiningMap π) :
    f = 0 := by
  have hle : ⨆ j, centralSpace A χ j ≤ LinearMap.ker f.toLinearMap :=
    iSup_le fun j v hv => intertwiningMap_apply_eq_zero hπ f (h j) hv
  rw [iSup_centralSpace_eq_top s χ hχ hgr, top_le_iff] at hle
  ext v
  exact LinearMap.ker_eq_top.mp hle ▸ rfl

include hχ hgr hπ in
theorem rank_intertwiningMap_eq_zero (h : ∀ i, χ i ≠ ω) :
    Module.rank k (A.ρ.IntertwiningMap π) = 0 := by
  have : Subsingleton (A.ρ.IntertwiningMap π) :=
    ⟨fun f g => (intertwiningMap_eq_zero_of_forall_ne s χ hχ hgr hπ h f).trans
      (intertwiningMap_eq_zero_of_forall_ne s χ hχ hgr hπ h g).symm⟩
  exact rank_subsingleton' k _

section Graded

variable (i : Fin n)

/-- The sum of the central character spaces other than the `i`-th, as a subrepresentation. -/
abbrev otherCentralSpaces (A : Rep.{uV} k G) {n : ℕ} (χ : Fin n → Subgroup.center G →* kˣ)
    (i : Fin n) : Subrepresentation A.ρ :=
  ⨆ (j) (_ : j ≠ i), centralCharacterSpace A.ρ (χ j) 1

omit [Infinite k] in
theorem otherCentralSpaces_toSubmodule :
    (otherCentralSpaces A χ i).toSubmodule = ⨆ (j) (_ : j ≠ i), centralSpace A χ j := by
  simp only [otherCentralSpaces, Langlands.Subrepresentation.toSubmodule_iSup]

include hχ hgr in
theorem isCompl_centralSpace :
    IsCompl (centralSpace A χ i) (otherCentralSpaces A χ i).toSubmodule := by
  have hsplit := splitting_of_distinct_centralCharacters s χ hχ hgr
  rw [otherCentralSpaces_toSubmodule]
  refine ⟨hsplit.2.1 i, codisjoint_iff.mpr ?_⟩
  rw [← iSup_split_single (centralSpace A χ) i]
  exact iSup_centralSpace_eq_top s χ hχ hgr

include hχ hgr in
/-- The projection onto the `i`-th central character space along the others. -/
def centralProjection :
    A.ρ.IntertwiningMap (centralCharacterSpace A.ρ (χ i) 1).toRepresentation where
  toLinearMap := Submodule.projectionOnto _ _ (isCompl_centralSpace s χ hχ hgr i)
  isIntertwining' g := by
    have hc := isCompl_centralSpace s χ hχ hgr i
    ext v
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hc.codisjoint.eq_top ▸ Submodule.mem_top :
      v ∈ centralSpace A χ i ⊔ (otherCentralSpaces A χ i).toSubmodule)
    have hga : A.ρ g a ∈ centralSpace A χ i :=
      (centralCharacterSpace A.ρ (χ i) 1).apply_mem_toSubmodule g ha
    have hgb : A.ρ g b ∈ (otherCentralSpaces A χ i).toSubmodule :=
      (otherCentralSpaces A χ i).apply_mem_toSubmodule g hb
    simp only [LinearMap.comp_apply, map_add, Submodule.coe_add]
    rw [Submodule.projectionOnto_apply_of_mem_left hc hga,
      Submodule.projectionOnto_apply_of_mem_left hc ha,
      Submodule.projectionOnto_apply_right hc ⟨_, hgb⟩,
      Submodule.projectionOnto_apply_right hc ⟨_, hb⟩, map_zero]
    simp only [ZeroMemClass.coe_zero, add_zero]
    rfl

/-- The inclusion of the `i`-th central character space. -/
def centralInclusion (A : Rep.{uV} k G) {n : ℕ} (χ : Fin n → Subgroup.center G →* kˣ)
    (i : Fin n) :
    (centralCharacterSpace A.ρ (χ i) 1).toRepresentation.IntertwiningMap A.ρ where
  toLinearMap := (centralSpace A χ i).subtype
  isIntertwining' _ := rfl

include hχ hπ in
omit [Infinite k] in
theorem intertwiningMap_apply_eq_zero_of_mem_other (hi : χ i = ω) (f : A.ρ.IntertwiningMap π)
    {v : A} (hv : v ∈ (otherCentralSpaces A χ i).toSubmodule) : f v = 0 := by
  rw [otherCentralSpaces_toSubmodule] at hv
  have hle : ⨆ (j) (_ : j ≠ i), centralSpace A χ j ≤ LinearMap.ker f.toLinearMap :=
    iSup₂_le fun j hj w hw =>
      intertwiningMap_apply_eq_zero hπ f (fun he => hj (hχ (he.trans hi.symm))) hw
  exact hle hv

include hχ hgr hπ in
/-- Restriction to the `i`-th central character space, when `ω = χ i`, is a linear
equivalence of intertwiner spaces. -/
def centralRestrictionEquiv (hi : χ i = ω) :
    A.ρ.IntertwiningMap π ≃ₗ[k]
      (centralCharacterSpace A.ρ (χ i) 1).toRepresentation.IntertwiningMap π where
  toFun f := f.comp (centralInclusion A χ i)
  invFun g := g.comp (centralProjection s χ hχ hgr i)
  left_inv f := by
    have hc := isCompl_centralSpace s χ hχ hgr i
    ext v
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hc.codisjoint.eq_top ▸ Submodule.mem_top :
      v ∈ centralSpace A χ i ⊔ (otherCentralSpaces A χ i).toSubmodule)
    change f ((Submodule.projectionOnto _ _ hc (a + b) : centralSpace A χ i) : A) = f (a + b)
    rw [map_add, Submodule.projectionOnto_apply_of_mem_left hc ha,
      Submodule.projectionOnto_apply_right hc ⟨_, hb⟩, add_zero, map_add,
      intertwiningMap_apply_eq_zero_of_mem_other χ hχ hπ i hi f hb, add_zero]
  right_inv g := by
    ext v
    change g (Submodule.projectionOnto _ _ (isCompl_centralSpace s χ hχ hgr i) (v : A)) = g v
    rw [Submodule.projectionOnto_apply_left]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hχ hgr hπ in
/-- When `ω = χ i`, the intertwiners `A → π` have the rank of the intertwiners from the
`i`-th successive quotient to `π`. -/
theorem rank_intertwiningMap_eq_graded (hi : χ i = ω) :
    Module.rank k (A.ρ.IntertwiningMap π) =
      Module.rank k ((s.gradedRepresentation i).ρ.IntertwiningMap π) := by
  obtain ⟨e⟩ := (splitting_of_distinct_centralCharacters s χ hχ hgr).1 i
  exact ((centralRestrictionEquiv s χ hχ hgr hπ i hi).trans
    (intertwiningMapCongrLeft e)).rank_eq

end Graded

end Langlands.CentralCharacterSplitting
