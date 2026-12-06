import Langlands.Cohomology.DiscreteProductModuleSheaf
import Langlands.Sheaf.RestrictScalarsSheaf
import Mathlib.CategoryTheory.Sites.Adjunction

/-! # Scalar morphisms on a disjoint union of copies -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Langlands.Topology

namespace Langlands.Cohomology.DiscreteProductModuleSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
set_option autoImplicit false

variable {X Y : TopCat.{u}} {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
  (e : X ≃ₜ I × Y) {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

set_option hygiene false in
local notation "res(" T ")" => Langlands.Sheaf.RestrictScalarsSheaf.functor (X := T) φ

private instance restrictScalarsRightAdjoint (T : TopCat.{u}) : (res(T)).IsRightAdjoint := by
  let J := Opens.grothendieckTopology T
  let F := ModuleCat.restrictScalars.{u} φ
  have : J.HasSheafCompose F :=
    { isSheaf := fun P hP =>
        (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} R)) _).mpr
          ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} S)) _).mp hP) }
  exact (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ)).isRightAdjoint

private abbrev copies {T : Type u} [CommRing T] (A : Y.Sheaf (ModuleCat.{u} T)) :
    Discrete I ⥤ X.Sheaf (ModuleCat.{u} T) :=
  Discrete.functor fun j => (TopCat.Sheaf.pushforward (ModuleCat.{u} T) (copyInclusion e j)).obj A

variable {A : Y.Sheaf (ModuleCat.{u} R)} {B : Y.Sheaf (ModuleCat.{u} S)}
  (a : A ⟶ (res(Y)).obj B)

private def copyScalarMap : copies e A ⟶ copies e B ⋙ res(X) :=
  Discrete.natTrans fun j => (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (copyInclusion e j.as)).map a

/-- A coefficient morphism into a scalar-restricted sheaf gives the same
coefficient morphism on all copies of the quotient. -/
def replicatedSheafScalarMap :
    replicatedSheaf e R A ⟶ (res(X)).obj (replicatedSheaf e S B) :=
  lim.map (copyScalarMap e φ a) ≫ (preservesLimitIso (res(X)) (copies e B)).inv

private theorem replicatedSheafScalarMap_π (j : I) :
    replicatedSheafScalarMap e φ a ≫ (res(X)).map (limit.π (copies e B) ⟨j⟩) =
      limit.π (copies e A) ⟨j⟩ ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R)
        (copyInclusion e j)).map a := by
  rw [replicatedSheafScalarMap, Category.assoc, preservesLimitIso_inv_π, lim_map, limMap_π]
  rfl

/-- In the product of the sections on the copies, the replicated coefficient
morphism evaluates by the original section map on each copy. -/
theorem replicatedSheafScalarMap_sections (O : Opens X)
    (s : (replicatedSheaf e R A).obj.obj (op O)) (j : I) :
    (replicatedSheafSectionsIso e S B O).hom ((replicatedSheafScalarMap e φ a).hom.app (op O) s) j =
      a.hom.app (op (productComponentOpen e O j)) ((replicatedSheafSectionsIso e R A O).hom s j) := by
  rw [replicatedSheafSectionsIso_hom_apply, replicatedSheafSectionsIso_hom_apply]
  exact ConcreteCategory.congr_hom (congr_app
    (congrArg (fun t => t.hom) (replicatedSheafScalarMap_π e φ a j)) (op O)) s

end Langlands.Cohomology.DiscreteProductModuleSheaf
