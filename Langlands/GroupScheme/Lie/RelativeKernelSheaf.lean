import Langlands.GroupScheme.Lie.RelativeKernelPresheaf
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Subsheaf

/-! # The identity-kernel sheaf on schemes over the base -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

variable {S : Scheme.{u}}

/-- The endofunctor of split thickenings over the base. -/
def infinitesimalFunctor (S : Scheme.{u}) : Over S ⥤ Over S where
  obj T := infinitesimal T
  map f := infinitesimalMap f
  map_id := infinitesimalMap_id
  map_comp := infinitesimalMap_comp

/-- Product with the integral dual numbers is pullback along the first
projection followed by composition with the same projection. -/
def infinitesimalFunctorIso (S : Scheme.{u}) :
    let p : S ⨯ dualSpec ⟶ S := prod.fst
    Over.pullback p ⋙ Over.map p ≅ infinitesimalFunctor S := by
  let p : S ⨯ dualSpec ⟶ S := prod.fst
  refine NatIso.ofComponents (fun T => Over.isoMk (pullbackProdFstIsoProd T.hom dualSpec) ?_) ?_
  · change (pullbackProdFstIsoProd T.hom dualSpec).hom ≫ prod.fst ≫ T.hom =
      pullback.snd T.hom p ≫ p
    rw [pullbackProdFstIsoProd_hom_fst_assoc]
    exact pullback.condition
  · intro X Y f
    apply Over.OverMorphism.ext
    change pullback.map X.hom p Y.hom p f.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (pullbackProdFstIsoProd Y.hom dualSpec).hom =
      (pullbackProdFstIsoProd X.hom dualSpec).hom ≫ prod.map f.left (𝟙 dualSpec)
    apply prod.hom_ext <;> simp [p]

theorem infinitesimalFunctor_isContinuous (J : GrothendieckTopology Scheme.{u}) :
    (infinitesimalFunctor S).IsContinuous (J.over S) (J.over S) := by
  have := Functor.isContinuous_comp (Over.pullback (prod.fst : S ⨯ dualSpec ⟶ S))
    (Over.map prod.fst) (J.over S) (J.over (S ⨯ dualSpec)) (J.over S)
  exact Functor.isContinuous_of_iso (infinitesimalFunctorIso S) _ _

variable (G : GroupScheme S)

/-- The kernel as a subfunctor of all maps out of the thickening. -/
def relativeKernelSubfunctor : Subfunctor ((infinitesimalFunctor S).op ⋙ yoneda.obj G.X) where
  obj T := { x | infinitesimalZero T.unop ≫ x = 1 }
  map f x hx := (relativeKernelMap G f.unop ⟨x, hx⟩).property

/-- The kernel presheaf satisfies descent for any subcanonical topology on schemes. -/
theorem relativeKernelPresheaf_isSheaf (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical] :
    Presheaf.IsSheaf (J.over S) (relativeKernelPresheaf G) := by
  have hy : Presieve.IsSheaf (J.over S) (yoneda.obj G.X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have := infinitesimalFunctor_isContinuous (S := S) J
  have ht : Presieve.IsSheaf (J.over S) ((infinitesimalFunctor S).op ⋙ yoneda.obj G.X) :=
    (infinitesimalFunctor S).op_comp_isSheaf_of_types (J.over S) (J.over S)
      ⟨_, (isSheaf_iff_isSheaf_of_type _ _).2 hy⟩
  apply (isSheaf_iff_isSheaf_of_type _ _).2
  change Presieve.IsSheaf (J.over S) ((relativeKernelSubfunctor G).toFunctor ⋙ uliftFunctor.{u+1})
  rw [Presieve.isSheaf_comp_uliftFunctor_iff, Subfunctor.isSheaf_iff _ ht]
  intro T x hx
  change infinitesimalZero T.unop ≫ x = 1
  apply (hy.isSeparated _ hx).ext
  intro U f hf
  change f ≫ infinitesimalZero T.unop ≫ x = f ≫ (1 : T.unop ⟶ G.X)
  rw [MonObj.comp_one]
  exact (infinitesimalZero_map_assoc f x).symm.trans hf

/-- The relative Lie kernel as a sheaf on the big slice. -/
def relativeKernelSheaf (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical] :
    Sheaf (J.over S) (Type (u + 1)) :=
  ⟨relativeKernelPresheaf G, relativeKernelPresheaf_isSheaf G J⟩

end Langlands.GroupScheme.Lie
