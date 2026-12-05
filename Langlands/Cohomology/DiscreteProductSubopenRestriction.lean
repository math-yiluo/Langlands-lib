import Langlands.Cohomology.DiscreteProductModuleSheaf

/-! # Restriction of a replicated sheaf to an open inside one copy -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Langlands.Topology Langlands.Cohomology.DisjointOpenSections

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.DiscreteProductModuleSheaf

variable {X Y : TopCat.{u}} {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
  (e : X ≃ₜ I × Y) (R : Type u) [CommRing R] (F : Y.Sheaf (ModuleCat.{u} R))

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "G" => replicatedSheaf e R F
set_option hygiene false in
local notation "W(" O "," j ")" => productComponentOpen e O j

omit [DiscreteTopology I] [Finite I] in
private theorem symm_label_apply (j : I) (x : X) (hx : (e x).1 = j) :
    e.symm (j, (e x).2) = x := by
  calc e.symm (j, (e x).2) = e.symm ((e x).1, (e x).2) := by rw [hx]
    _ = x := by rw [Prod.mk.eta, e.symm_apply_apply]

omit [Finite I] in
private theorem other_component_empty (j i : I) (hji : i ≠ j) (O : Opens X)
    (hO : O ≤ copyOpen e j) : W(O,i) = ⊥ := by
  ext y
  change e.symm (i, y) ∈ O ↔ False
  exact ⟨fun hy => hji (by simpa [copyOpen] using hO hy), False.elim⟩

private def componentProjectionIso (O : Opens X) (j : I) (hO : O ≤ copyOpen e j) :
    (G).obj.obj (op O) ≅ F.obj.obj (op W(O,j)) := by
  classical
  refine replicatedSheafSectionsIso e R F O ≪≫
    (LinearEquiv.ofBijective (LinearMap.proj j) ?_).toModuleIso
  constructor
  · intro s t hx
    funext i
    by_cases h : i = j
    · subst i
      exact hx
    · have : Subsingleton (F.obj.obj (op W(O,i))) := by
        rw [other_component_empty e j i h O hO]
        exact subsingleton_bot F
      exact Subsingleton.elim _ _
  · intro t
    exact ⟨(Pi.single j t : ∀ i, F.obj.obj (op W(O,i))), Pi.single_eq_same _ _⟩

private theorem componentProjectionIso_hom (O : Opens X) (j : I) (hO : O ≤ copyOpen e j)
    (s : (G).obj.obj (op O)) :
    (componentProjectionIso e R F O j hO).hom s = (replicatedSheafSectionsIso e R F O).hom s j :=
  rfl

variable (j : I) (O : Opens X) (hO : O ≤ copyOpen e j)

set_option linter.unusedSectionVars false in
include hO in
omit [Finite I] in
private theorem symm_label_mem (x : O) : e.symm (j, (e x.val).2) ∈ O := by
  rw [symm_label_apply e j x.val (hO x.property)]
  exact x.property

/-- An open contained in one copy is homeomorphic to the open it induces on the factor. -/
def subopenComponentHomeomorph : W(O,j) ≃ₜ O where
  toFun y := ⟨e.symm (j, y.val), y.property⟩
  invFun x := ⟨(e x.val).2, symm_label_mem e j O hO x⟩
  left_inv y := by
    apply Subtype.ext
    change (e (e.symm (j, y.val))).2 = y.val
    rw [e.apply_symm_apply]
  right_inv x := Subtype.ext (symm_label_apply e j x.val (hO x.property))
  continuous_toFun := ((e.symm.continuous.comp
    (continuous_const.prodMk continuous_subtype_val))).subtype_mk _
  continuous_invFun := (continuous_snd.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _

set_option hygiene false in
local notation "kO" => O.isOpenEmbedding.functor
set_option hygiene false in
local notation "kW" => (W(O,j)).isOpenEmbedding.functor
set_option hygiene false in
local notation "fW" => (TopCat.isoOfHomeo (X := TopCat.of W(O,j)) (Y := TopCat.of O)
  (subopenComponentHomeomorph e j O hO)).hom

include hO in
omit [Finite I] in
private theorem subopen_image_le (V : Opens (TopCat.of O)) : (kO).obj V ≤ copyOpen e j := by
  intro x hx
  change x ∈ (O.inclusion' : O → X) '' (V : Set O) at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact hO y.property

omit [Finite I] in
private theorem subopen_component_eq (V : Opens (TopCat.of O)) :
    W((kO).obj V,j) = (kW).obj ((Opens.map fW).obj V) := by
  ext y
  change e.symm (j, y) ∈ (O.inclusion' : O → X) '' (V : Set O) ↔
    y ∈ ((W(O,j)).inclusion' : W(O,j) → Y) '' ((fW) ⁻¹' (V : Set O))
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hyW : y ∈ W(O,j) := by
      change e.symm (j, y) ∈ O
      rw [← hzy]
      exact z.property
    refine ⟨⟨y, hyW⟩, ?_, rfl⟩
    have hz' : z = ⟨e.symm (j, y), hyW⟩ := Subtype.ext hzy
    change (⟨e.symm (j, y), hyW⟩ : O) ∈ (V : Set O)
    rw [← hz']
    exact hz
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨e.symm (j, w.val), w.property⟩, hw, rfl⟩

/-- On an open contained in one copy, the replicated sheaf is the given sheaf on the
induced open of the factor, transported along the homeomorphism of the two opens. -/
def replicatedSheafSubopenRestrictionIso :
    (OpenDerivedEvaluation.restrict O R).obj G ≅
      (TopCat.Sheaf.pushforward Mod fW).obj ((OpenDerivedEvaluation.restrict W(O,j) R).obj F) := by
  refine (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of O)) Mod).preimageIso ?_
  refine NatIso.ofComponents (fun V =>
    componentProjectionIso e R F ((kO).obj V.unop) j (subopen_image_le e j O hO V.unop) ≪≫
      F.obj.mapIso (eqToIso (congrArg op (subopen_component_eq e j O hO V.unop)))) ?_
  intro V' V b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  have h1 := replicatedSheafSectionsIso_restrict e R F ((kO).map b.unop) s j
  change F.obj.map _ ((replicatedSheafSectionsIso e R F ((kO).obj V.unop)).hom
      ((G).obj.map ((kO).map b.unop).op s) j) =
    F.obj.map _ (F.obj.map _ ((replicatedSheafSectionsIso e R F ((kO).obj V'.unop)).hom s j))
  rw [h1, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
    ← F.obj.map_comp]
  congr 1

end Langlands.Cohomology.DiscreteProductModuleSheaf
