import Langlands.Cohomology.DiscreteProductModuleSheafTransport

/-! # Section coordinates of replicated transport -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.DiscreteProductModuleSheaf

open Langlands.Topology

variable {X Y X' Y' : TopCat.{u}} {I : Type u}
  [TopologicalSpace I] [DiscreteTopology I] [Finite I]
  (e : X ≃ₜ I × Y) (e' : X' ≃ₜ I × Y') (R : Type u) [CommRing R]
  {f : X ⟶ X'} {g : Y ⟶ Y'}
  (h : ∀ j, g ≫ copyInclusion e' j = copyInclusion e j ≫ f)

include h in
omit [Finite I] in
/-- The preimage of a component open under the factor map is the component
open of the preimage under the replicated map. -/
theorem productComponentOpen_preimage (O : Opens X') (j : I) :
    (Opens.map g).obj (productComponentOpen e' O j) =
      productComponentOpen e ((Opens.map f).obj O) j :=
  congrArg (fun k : Y ⟶ X' => (Opens.map k).obj O) (h j)

set_option hygiene false in
local notation "dir(" f ")" => TopCat.Sheaf.pushforward (ModuleCat.{u} R) f

private theorem sheafPushforward_eqToHom_app {Z T : TopCat.{u}} {a b : Z ⟶ T}
    (h : a = b) (A : Z.Sheaf (ModuleCat.{u} R)) (O : Opens T) :
    (eqToHom (congrArg (fun k => (dir(k)).obj A) h)).hom.app (op O) =
      A.obj.map (eqToHom (congrArg (fun k : Z ⟶ T => op ((Opens.map k).obj O)) h)) := by
  subst b
  simp
  rfl

variable {A : Y.Sheaf (ModuleCat.{u} R)} {B : Y'.Sheaf (ModuleCat.{u} R)}
  (a : B ⟶ (dir(g)).obj A)

/-- The section map of the replicated transport applies the factor
coefficient morphism in each copy, under the identification of preimages. -/
theorem replicatedSheafPushforwardMap_sections (O : Opens X')
    (s : (replicatedSheaf e' R B).obj.obj (op O)) (j : I) :
    (replicatedSheafSectionsIso e R A ((Opens.map f).obj O)).hom
        ((replicatedSheafPushforwardMap e e' R h a).hom.app (op O) s) j =
      A.obj.map (eqToHom (congrArg op (productComponentOpen_preimage e e' h O j)))
        (a.hom.app (op (productComponentOpen e' O j))
          ((replicatedSheafSectionsIso e' R B O).hom s j)) := by
  rw [replicatedSheafSectionsIso_hom_apply, replicatedSheafSectionsIso_hom_apply]
  have hπ := congrArg (fun r => r.hom.app (op O))
    (replicatedSheafPushforwardMap_projection e e' R h a j)
  change (replicatedSheafPushforwardMap e e' R h a).hom.app (op O) ≫
      (replicatedSheafProjection e R A j).hom.app (op ((Opens.map f).obj O)) =
    (replicatedSheafProjection e' R B j).hom.app (op O) ≫
      a.hom.app (op (productComponentOpen e' O j)) ≫
        (eqToHom (congrArg (fun k => (dir(k)).obj A) (h j))).hom.app (op O) at hπ
  erw [sheafPushforward_eqToHom_app R (h j) A O] at hπ
  exact ConcreteCategory.congr_hom hπ s

end Langlands.Cohomology.DiscreteProductModuleSheaf
