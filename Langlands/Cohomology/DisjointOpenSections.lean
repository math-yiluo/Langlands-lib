import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Module sheaf sections on a disjoint open cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.DisjointOpenSections

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- The empty open has a unique section of a sheaf of modules. -/
theorem subsingleton_bot (F : X.Sheaf (ModuleCat.{u} R)) :
    Subsingleton (F.obj.obj (op (⊥ : Opens X))) := by
  let E : ULift.{u} Empty → Opens X := fun i => i.down.elim
  have e : iSup E = ⊥ := iSup_of_empty E
  rw [← e]
  let t (i : ULift.{u} Empty) : F.obj.obj (op (E i)) := i.down.elim
  obtain ⟨s, _, huniq⟩ := TopCat.Sheaf.existsUnique_gluing F E t (fun i => i.down.elim)
  exact ⟨fun a b => (huniq a (fun i => i.down.elim)).trans (huniq b (fun i => i.down.elim)).symm⟩

variable {I : Type u} (U : I → Opens X) (hU : Pairwise fun i j => U i ⊓ U j = ⊥)
  (F : X.Sheaf (ModuleCat.{u} R))

/-- Restriction to a disjoint open cover identifies the sections on its union with the
product of the sections on the members. -/
def disjointCoverSectionsIso :
    F.obj.obj (op (iSup U)) ≅ ModuleCat.of R (∀ i, F.obj.obj (op (U i))) := by
  classical
  let L : F.obj.obj (op (iSup U)) →ₗ[R] (∀ i, F.obj.obj (op (U i))) :=
    LinearMap.pi fun i => (F.obj.map (Opens.leSupr U i).op).hom
  have hb : ∀ t : ∀ i, F.obj.obj (op (U i)), ∃! s, L s = t := by
    intro t
    have ht : TopCat.Presheaf.IsCompatible F.obj U t := by
      intro i j
      by_cases h : i = j
      · subst j
        congr 1
      · have : Subsingleton (F.obj.obj (op (U i ⊓ U j))) := by
          rw [hU h]
          exact subsingleton_bot F
        exact Subsingleton.elim _ _
    obtain ⟨s, hs, hu⟩ := TopCat.Sheaf.existsUnique_gluing F U t ht
    exact ⟨s, funext hs, fun t' ht' => hu t' (congrFun ht')⟩
  exact (LinearEquiv.ofBijective L ((Function.bijective_iff_existsUnique L).mpr hb)).toModuleIso

@[simp] theorem disjointCoverSectionsIso_hom_apply (s : F.obj.obj (op (iSup U))) (i : I) :
    (disjointCoverSectionsIso U hU F).hom s i = F.obj.map (Opens.leSupr U i).op s := rfl

/-- The union comparison is natural in morphisms of sheaves. -/
theorem disjointCoverSectionsIso_natural {G : X.Sheaf (ModuleCat.{u} R)} (f : F ⟶ G)
    (s : F.obj.obj (op (iSup U))) (i : I) :
    (disjointCoverSectionsIso U hU G).hom (f.hom.app (op (iSup U)) s) i =
      f.hom.app (op (U i)) ((disjointCoverSectionsIso U hU F).hom s i) := by
  exact (NatTrans.naturality_apply f.hom (Opens.leSupr U i).op s).symm

end Langlands.Cohomology.DisjointOpenSections
