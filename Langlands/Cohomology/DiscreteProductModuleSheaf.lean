import Langlands.Cohomology.DisjointOpenCohomology
import Langlands.Cohomology.SheafCohomologyHomeomorph
import Langlands.Topology.DiscreteProductCoverOpens
import Mathlib.Topology.Sheaves.Functors

/-! # Module sheaves repeated on the copies of a discrete product -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Langlands.Topology Langlands.Cohomology.DisjointOpenSections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.DiscreteProductModuleSheaf

variable {X Y : TopCat.{u}} {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
  (e : X ≃ₜ I × Y) (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R

/-- The clopen copy at a fixed discrete label. -/
def copyOpen (j : I) : Opens X :=
  ⟨(fun x => (e x).1) ⁻¹' {j}, (isOpen_discrete _).preimage (continuous_fst.comp e.continuous)⟩

omit [DiscreteTopology I] [Finite I] in
private theorem copy_symm_apply (j : I) (x : X) (hx : (e x).1 = j) :
    e.symm (j, (e x).2) = x := by
  calc e.symm (j, (e x).2) = e.symm ((e x).1, (e x).2) := by rw [hx]
    _ = x := by rw [Prod.eta, e.symm_apply_apply]

omit [Finite I] in
private theorem symm_mem_copyOpen (j : I) (y : Y) : e.symm (j, y) ∈ copyOpen e j := by
  change (e (e.symm (j, y))).1 = j
  rw [e.apply_symm_apply]

/-- Each labelled copy is homeomorphic to the factor. -/
def copyHomeomorph (j : I) : Y ≃ₜ copyOpen e j where
  toFun y := ⟨e.symm (j, y), symm_mem_copyOpen e j y⟩
  invFun x := (e x.val).2
  left_inv y := by change (e (e.symm (j, y))).2 = y; rw [e.apply_symm_apply]
  right_inv x := Subtype.ext (copy_symm_apply e j x.val x.property)
  continuous_toFun := (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk
    (fun y => symm_mem_copyOpen e j y)
  continuous_invFun := continuous_snd.comp (e.continuous.comp continuous_subtype_val)

/-- The inclusion from the factor into a labelled copy of the product. -/
def copyInclusion (j : I) : Y ⟶ X :=
  (TopCat.isoOfHomeo (copyHomeomorph e j)).hom ≫ (copyOpen e j).inclusion'

omit [Finite I] in
/-- Different copies are disjoint. -/
theorem pairwise_copyOpen : Pairwise fun i j => copyOpen e i ⊓ copyOpen e j = ⊥ := by
  intro i j h
  ext x
  change ((e x).1 = i ∧ (e x).1 = j) ↔ False
  exact ⟨fun hx => h (hx.1.symm.trans hx.2), False.elim⟩

omit [Finite I] in
/-- The copies cover the whole space. -/
theorem iSup_copyOpen : iSup (copyOpen e) = ⊤ := by
  ext x
  simp only [Opens.coe_iSup, Set.mem_iUnion, Opens.coe_top, Set.mem_univ, iff_true]
  exact ⟨(e x).1, rfl⟩

variable (F : Y.Sheaf Mod)

private def copiedSheaves : Discrete I ⥤ X.Sheaf Mod :=
  Discrete.functor fun j => (TopCat.Sheaf.pushforward Mod (copyInclusion e j)).obj F

/-- The sheaf on the product given by the same module sheaf on every copy. -/
def replicatedSheaf : X.Sheaf Mod := limit (copiedSheaves e R F)

set_option hygiene false in
local notation "G" => replicatedSheaf e R F
set_option hygiene false in
local notation "W(" O "," j ")" => productComponentOpen e O j

/-- On an open the replicated sheaf is the product of the sections on the actual
preimages in the labelled copies. -/
def replicatedSheafSectionsIso (O : Opens X) :
    (G).obj.obj (op O) ≅ ModuleCat.of R (∀ j : I, F.obj.obj (op W(O,j))) :=
  preservesLimitIso (OpenDerivedEvaluation.evaluation O R) (copiedSheaves e R F) ≪≫
    discreteModuleLimitIso R _

@[simp] theorem replicatedSheafSectionsIso_hom_apply (O : Opens X) (s : (G).obj.obj (op O)) (j : I) :
    (replicatedSheafSectionsIso e R F O).hom s j =
      (limit.π (copiedSheaves e R F) ⟨j⟩).hom.app (op O) s := by
  have key := preservesLimitIso_hom_π (OpenDerivedEvaluation.evaluation O R)
    (copiedSheaves e R F) ⟨j⟩
  exact (discreteModuleLimitIso_hom_apply R _ _ j).trans (ConcreteCategory.congr_hom key s)

/-- Restriction in the replicated sheaf is restriction on each copy. -/
theorem replicatedSheafSectionsIso_restrict {O O' : Opens X} (b : O' ⟶ O)
    (s : (G).obj.obj (op O)) (j : I) :
    (replicatedSheafSectionsIso e R F O').hom ((G).obj.map b.op s) j =
      F.obj.map (homOfLE (show W(O',j) ≤ W(O,j) from fun _ hx => b.le hx)).op
        ((replicatedSheafSectionsIso e R F O).hom s j) := by
  rw [replicatedSheafSectionsIso_hom_apply, replicatedSheafSectionsIso_hom_apply]
  exact NatTrans.naturality_apply (limit.π (copiedSheaves e R F) ⟨j⟩).hom b.op s

omit [Finite I] in
private theorem other_copy_preimage_empty (j i : I) (hji : i ≠ j) (O : Opens X)
    (hO : O ≤ copyOpen e j) : W(O,i) = ⊥ := by
  ext y
  change e.symm (i, y) ∈ O ↔ False
  exact ⟨fun hy => hji (by simpa [copyOpen] using hO hy), False.elim⟩

private def sectionProjectionIsoOnCopy (O : Opens X) (j : I) (hO : O ≤ copyOpen e j) :
    (G).obj.obj (op O) ≅ F.obj.obj (op W(O,j)) := by
  classical
  refine replicatedSheafSectionsIso e R F O ≪≫ (LinearEquiv.ofBijective (LinearMap.proj j) ?_).toModuleIso
  constructor
  · intro s t hx
    funext i
    by_cases h : i = j
    · subst i
      exact hx
    · have : Subsingleton (F.obj.obj (op W(O,i))) := by
        rw [other_copy_preimage_empty e j i h O hO]
        exact subsingleton_bot F
      exact Subsingleton.elim _ _
  · intro t
    exact ⟨(Pi.single j t : ∀ i, F.obj.obj (op W(O,i))), Pi.single_eq_same _ _⟩

private theorem sectionProjectionIsoOnCopy_hom (O : Opens X) (j : I) (hO : O ≤ copyOpen e j)
    (s : (G).obj.obj (op O)) :
    (sectionProjectionIsoOnCopy e R F O j hO).hom s =
      (replicatedSheafSectionsIso e R F O).hom s j := rfl

section Restriction

variable (j : I)

set_option quotPrecheck false
set_option hygiene false in
local notation "B" => copyOpen e j
set_option hygiene false in
local notation "k" => (B).isOpenEmbedding.functor
set_option hygiene false in
local notation "f" => (TopCat.isoOfHomeo (X := Y) (Y := TopCat.of (copyOpen e j))
  (copyHomeomorph e j)).hom

omit [Finite I] in
private theorem subOpen_le_copy (V : Opens B) : (k).obj V ≤ B := by
  intro x hx
  change x ∈ ((B).inclusion' : B → X) '' (V : Set B) at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.property

omit [Finite I] in
private theorem subOpen_preimage (V : Opens B) : W((k).obj V,j) = (Opens.map f).obj V := by
  ext y
  change e.symm (j, y) ∈ ((B).inclusion' : B → X) '' (V : Set B) ↔ copyHomeomorph e j y ∈ V
  constructor
  · rintro ⟨z, hz, he⟩
    have he' : z = copyHomeomorph e j y := Subtype.ext he
    exact he' ▸ hz
  · intro hy
    exact ⟨copyHomeomorph e j y, hy, rfl⟩

/-- Restricting the replicated sheaf to one copy recovers the given sheaf via
that copy's homeomorphism with the factor. -/
def replicatedSheafRestrictionIso :
    (OpenDerivedEvaluation.restrict B R).obj G ≅ (TopCat.Sheaf.pushforward Mod f).obj F := by
  refine (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of B)) Mod).preimageIso ?_
  refine NatIso.ofComponents (fun V =>
    sectionProjectionIsoOnCopy e R F ((k).obj V.unop) j (subOpen_le_copy e j V.unop) ≪≫
      F.obj.mapIso (eqToIso (congrArg op (subOpen_preimage e j V.unop)))) ?_
  intro V' V b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  have h1 := replicatedSheafSectionsIso_restrict e R F ((k).map b.unop) s j
  change F.obj.map _ ((replicatedSheafSectionsIso e R F ((k).obj V.unop)).hom
      ((G).obj.map ((k).map b.unop).op s) j) =
    F.obj.map _ (F.obj.map _ ((replicatedSheafSectionsIso e R F ((k).obj V'.unop)).hom s j))
  rw [h1, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
    ← F.obj.map_comp]
  congr 1

end Restriction

/-- Cohomology of the replicated sheaf is the product of the cohomology modules
of the original sheaf on the factor. -/
def replicatedSheafCohomologyIso (n : ℕ) :
    (TopologicalDerivedSections.ordinaryCohomology X R n).obj G ≅
      ModuleCat.of R (I → (TopologicalDerivedSections.ordinaryCohomology Y R n).obj F) := by
  exact disjointOpenCohomologyIso R (copyOpen e) (pairwise_copyOpen e) (iSup_copyOpen e) G n ≪≫
    LinearEquiv.toModuleIso (LinearEquiv.piCongrRight fun j =>
      ((TopologicalDerivedSections.ordinaryCohomology (TopCat.of (copyOpen e j)) R n).mapIso
        (replicatedSheafRestrictionIso e R F j) ≪≫
          (SheafCohomologyHomeomorph.ordinaryCohomologyIso
            (TopCat.isoOfHomeo (X := Y) (Y := TopCat.of (copyOpen e j)) (copyHomeomorph e j))
              R n).symm.app F).toLinearEquiv)

end Langlands.Cohomology.DiscreteProductModuleSheaf
