import Langlands.GroupScheme.Loop.ConjugateAction
import Langlands.GroupScheme.Loop.IntegralDifferential
import Langlands.GroupScheme.Loop.LieChart

/-! # Integral Lie sections from the centralizer action -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open Langlands.GroupScheme.Lie FppfTorsor

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {θ : J ⟶ G} {x : Framed G A}
  {V : Over (Spec (CommRingCat.of (PowerSeries k)))} [ModObj G.X V]

namespace Framed.IntegralAction

attribute [local instance] LieChart.pulled

variable (a : x.IntegralAction θ) (C : LieChart G V) (j : relativeKernel J (𝟙_ _))

private def lieMap : x.P.X ⟶ (Over.pullback (discSpec A).hom).obj V :=
  ((C.pullback (discSpec A).hom).points x.P.X).symm
    (a.differential (𝟙 _) (LieChart.restrict (discSpec A).hom j _))

private theorem lieMap_points {W : Over (discSpec A).left} (p : W ⟶ x.P.X) :
    ((C.pullback (discSpec A).hom).points W (p ≫ a.lieMap C j)).val =
      (a.differential p (LieChart.restrict (discSpec A).hom j W)).val := by
  rw [LieChart.naturality, lieMap, Equiv.apply_symm_apply]
  change (relativeKernelMap _ p (a.differential _ _)).val = _
  rw [differential_comp, Category.comp_id, LieChart.restrict_comp]

/-- The differential of the action evaluated on a global element of `Lie J`,
viewed as a section of the associated bundle with fibre `V`. -/
def lieSection : x.P.SectionMap V := by
  refine ⟨a.lieMap C j, ?_⟩
  intro W g p
  apply ((C.pullback (discSpec A).hom).points W).injective
  apply Subtype.ext
  rw [lieMap_points, LieChart.adjoint, lieMap_points, differential_smul]

theorem lieSection_frame :
    (C.points _ (SectionMap.value (a.lieSection C j) x.frame)).val =
      infinitesimalMap (toUnit _) ≫ j.val ≫ θ.hom.hom := by
  unfold SectionMap.value
  rw [← LieChart.project_points]
  change LieChart.project (discSpec A).hom G _
    ((C.pullback (discSpec A).hom).points _ (x.frame ≫ a.lieMap C j)).val = _
  rw [lieMap_points, differential_frame, LieChart.project_map,
    LieChart.project_restrict, Category.assoc]

end Framed.IntegralAction

namespace SpringerDatum

variable {D : SpringerDatum G} (C : LieChart G D.V)

/-- Every global element of `Lie J` has integral image in the framed bundle. -/
def LieIntegral (C : LieChart G D.V) (θ : J ⟶ G) (x : Framed G A) : Prop :=
  ∀ j : relativeKernel J (𝟙_ _), ∃ s : x.P.SectionMap D.V,
    (C.points _ (SectionMap.value s x.frame)).val =
      infinitesimalMap (toUnit _) ≫ j.val ≫ θ.hom.hom

theorem lieIntegral_of_action (a : x.IntegralAction θ) : LieIntegral C θ x :=
  fun j => ⟨a.lieSection C j, a.lieSection_frame C j⟩

theorem sections_of_lieIntegral (j : relativeKernel J (𝟙_ _))
    (hj : j.val ≫ θ.hom.hom = (C.points _ D.gamma).val)
    (h : LieIntegral C θ x) : Nonempty (D.Sections x) := by
  obtain ⟨s, hs⟩ := h j
  refine ⟨s, ?_⟩
  apply (C.points _).injective
  apply Subtype.ext
  rw [hs, hj, C.naturality]

theorem detectedBy_of_lie (j : relativeKernel J (𝟙_ _))
    (hj : j.val ≫ θ.hom.hom = (C.points _ D.gamma).val) : D.DetectedBy θ :=
  fun _ a => sections_of_lieIntegral C j hj (lieIntegral_of_action C a)

theorem sections_iff_lieIntegral (he : D.Extends θ) (j : relativeKernel J (𝟙_ _))
    (hj : j.val ≫ θ.hom.hom = (C.points _ D.gamma).val) :
    Nonempty (D.Sections x) ↔ LieIntegral C θ x := by
  refine ⟨?_, sections_of_lieIntegral C j hj⟩
  rintro ⟨s⟩
  exact (he x s).elim (lieIntegral_of_action C)

end SpringerDatum

end Langlands.GroupScheme.Loop
