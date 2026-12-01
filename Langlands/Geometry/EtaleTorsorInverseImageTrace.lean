import Langlands.Geometry.EtaleTorsorCohomologyTrace
import Langlands.Geometry.EtaleGeometricCoefficientPullback
import Langlands.Geometry.EtaleInverseImageRestrictionCoherence

/-! # Trace along a finite geometric étale torsor and geometric cohomological pullback -/

noncomputable section

universe u wX wY wR

namespace Langlands.Geometry.EtaleTorsorTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Cohomology Langlands.Shimura.Coefficients Langlands.Geometry.EtalePullback
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {Γ : Type u} [Group Γ] (P : Action X.Etale Γ)
variable (R : Type u) [CommRing R] [Fintype Γ] (hP : IsFiniteGeometricTorsor X P)

/-- The trace on étale cohomology along a finite geometric étale torsor, from the cohomology of
the inverse image of a sheaf on the total scheme to the cohomology of the sheaf. -/
def inverseImageTrace (q : ℕ) :
    inverseImage (proj P) R ⋙ cohomology P.V.left R q ⟶ cohomology X R q :=
  Functor.whiskerRight (inverseImageIsoRestriction (proj P) R).hom (cohomology P.V.left R q) ≫
    cohomologyTrace P R hP q

theorem inverseImageTrace_app (q : ℕ) (F : ModuleSheaf X R) :
    (inverseImageTrace P R hP q).app F =
      (cohomology P.V.left R q).map ((inverseImageIsoRestriction (proj P) R).hom.app F) ≫
        (cohomologyTrace P R hP q).app F :=
  rfl

/-- The coefficient identification `σ_γ^* π^* F ≅ π^* F` of a deck transformation `σ_γ`. -/
def deckInverseImage (γ : Γ) (F : ModuleSheaf X R) :
    (inverseImage (deck P γ) R).obj ((inverseImage (proj P) R).obj F) ⟶
      (inverseImage (proj P) R).obj F :=
  (inverseImageComp R (proj P) (deck P γ)).hom.app F ≫
    (inverseImageCongr R (deck_comp P γ)).hom.app F

variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]
  [HasDerivedCategory.{wY} (ModuleSheaf P.V.left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- Geometric cohomological pullback to the total scheme followed by the trace is
multiplication by the order of the group. -/
theorem cohomologyPullback_inverseImageTrace (q : ℕ) (F : ModuleSheaf X R) :
    (cohomologyPullback (proj P) R q).app F ≫ (inverseImageTrace P R hP q).app F =
      Fintype.card Γ • 𝟙 _ := by
  rw [inverseImageTrace_app, cohomologyPullback_restriction_assoc, ← NatTrans.comp_app,
    cohomologyMap_cohomologyTrace, NatTrans.app_nsmul, NatTrans.id_app]

/-- The trace followed by geometric cohomological pullback to the total scheme is the sum of
the pullbacks along the deck transformations, with the coefficient identifications
`σ_γ^* π^* F ≅ π^* F`. -/
theorem inverseImageTrace_cohomologyPullback (q : ℕ) (F : ModuleSheaf X R) :
    (inverseImageTrace P R hP q).app F ≫ (cohomologyPullback (proj P) R q).app F =
      ∑ γ : Γ, cohomologyPullbackWithCoefficients (deck P γ) R q
        (deckInverseImage P R γ F) := by
  have hmap : (cohomologyPullback (proj P) R q).app F =
      (cohomologyMap (proj P) R q).app F ≫
        (cohomology P.V.left R q).map ((inverseImageIsoRestriction (proj P) R).inv.app F) := by
    rw [← cohomologyPullback_restriction, Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  rw [hmap, inverseImageTrace_app, Category.assoc, reassoc_of% cohomologyTrace_cohomologyMap,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hcoef : (inverseImageIsoRestriction (deck P γ) R).hom.app
        ((inverseImage (proj P) R).obj F) ≫
      (restriction (deck P γ) (ModuleCat.{u} R)).map
        ((inverseImageIsoRestriction (proj P) R).hom.app F) ≫
        (deckCoeff P R γ).hom.app F ≫ (inverseImageIsoRestriction (proj P) R).inv.app F =
          deckInverseImage P R γ F := by
    have h1 := congrArg (fun t => t.app F)
      (inverseImageIsoRestriction_comp R (proj P) (deck P γ))
    have h2 := congrArg (fun t => t.app F)
      (inverseImageIsoRestriction_congr R (deck_comp P γ))
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h1 h2
    rw [← (inverseImageIsoRestriction (deck P γ) R).hom.naturality_assoc]
    change (inverseImage (deck P γ) R).map ((inverseImageIsoRestriction (proj P) R).hom.app F) ≫
        (inverseImageIsoRestriction (deck P γ) R).hom.app _ ≫
        (restrictionComp (proj P) (ModuleCat.{u} R) (deck P γ)).hom.app F ≫
        (restrictionCongr R (deck_comp P γ)).hom.app F ≫
          (inverseImageIsoRestriction (proj P) R).inv.app F = _
    rw [← Category.assoc ((inverseImage (deck P γ) R).map _),
      ← Category.assoc (_ ≫ _), ← h1, Category.assoc, ← reassoc_of% h2,
      Iso.hom_inv_id_app, Category.comp_id]
    rfl
  rw [cohomologyMapWithCoefficients, cohomologyPullbackWithCoefficients]
  simp only [Category.assoc]
  rw [(cohomologyMap (deck P γ) R q).naturality_assoc, Functor.comp_map,
    ← cohomologyPullback_restriction_assoc]
  simp only [← CategoryTheory.Functor.map_comp]
  rw [hcoef]

end Langlands.Geometry.EtaleTorsorTrace
