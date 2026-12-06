import Langlands.Cohomology.TopologicalCohomologyPullback

/-! # Naturality of the cohomology comparison for inverse limits of sheaves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.TopologicalDerivedSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Y : TopCat.{u}} (R : Type u) [CommRing R] (f : X ⟶ Y)
  {J : Type u} [Category.{u} J]
  {T : J ⥤ ModuleSheaf Y R} {S : J ⥤ ModuleSheaf X R}

set_option hygiene false in
local notation "P" => TopCat.Sheaf.pullback (ModuleCat.{u} R) f
set_option hygiene false in
local notation "H" X:max q:max => ordinaryCohomology X R q

/-- Ordinary cohomology pullbacks from a compatible family of inverse-image
coefficient morphisms. -/
def cohomologyPullbackOfDiagram (q : ℕ) (a : T ⋙ P ⟶ S) : T ⋙ H Y q ⟶ S ⋙ H X q :=
  Functor.whiskerLeft T (cohomologyPullback R f q) ≫
    (Functor.associator T P (H X q)).inv ≫ Functor.whiskerRight a (H X q)

/-- The coefficient map from the inverse image of the limit sheaf to the
limit of the target sheaves. -/
def limitPullbackCoefficientMap (a : T ⋙ P ⟶ S) : (P).obj (limit T) ⟶ limit S :=
  limit.post T P ≫ lim.map a

/-- The canonical cohomology maps to the limits of cohomology commute with
pullback with the induced coefficient map on limit sheaves. -/
theorem cohomologyLimitPost_pullback (q : ℕ) (a : T ⋙ P ⟶ S) :
    limit.post T (H Y q) ≫ lim.map (cohomologyPullbackOfDiagram R f q a) =
      cohomologyPullbackMap R f q (limitPullbackCoefficientMap R f a) ≫ limit.post S (H X q) := by
  let c := cohomologyPullback R f q
  let b := limitPullbackCoefficientMap R f a
  apply limit.hom_ext
  intro j
  have hb : b ≫ limit.π S j = (P).map (limit.π T j) ≫ a.app j := by
    change (limit.post T P ≫ limMap a) ≫ limit.π S j = _
    rw [Category.assoc, limMap_π, limit.post_π_assoc]
  have hn : (H Y q).map (limit.π T j) ≫ c.app (T.obj j) =
      c.app (limit T) ≫ (H X q).map ((P).map (limit.π T j)) := c.naturality (limit.π T j)
  calc
    _ = (H Y q).map (limit.π T j) ≫ c.app (T.obj j) ≫ (H X q).map (a.app j) := by
      rw [Category.assoc, lim_map, limMap_π, limit.post_π_assoc]
      rfl
    _ = c.app (limit T) ≫ (H X q).map ((P).map (limit.π T j) ≫ a.app j) := by
      rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp]
    _ = _ := by
      rw [← hb, (H X q).map_comp, Category.assoc, limit.post_π]
      exact (Category.assoc _ _ _).symm

end Langlands.Cohomology.TopologicalDerivedSections
