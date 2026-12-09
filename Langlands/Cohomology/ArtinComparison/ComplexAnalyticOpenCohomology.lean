import Langlands.Cohomology.ArtinComparison.ComplexAnalyticOpenScalars
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteness
import Langlands.Cohomology.OpenDerivedEvaluation

/-! # Cohomology of an analytic module on an open subset -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

variable (Y : Over (Spec (.of ℂ))) (U : Opens (complexPoints Y))

/-- Restriction of a holomorphic module to an analytic open, by precomposition
with the functor sending each open of the subspace to its image. -/
def complexAnalyticModuleRestrict :
    SheafOfModules.{0} (complexHolomorphicRings Y) ⥤
      SheafOfModules.{0} (complexHolomorphicRingsOn Y U) := by
  let F : Opens (TopCat.of U) ⥤ Opens (complexPoints Y) := U.isOpenEmbedding.functor
  letI : F.IsContinuous (Opens.grothendieckTopology (TopCat.of U))
      (Opens.grothendieckTopology (complexPoints Y)) := U.isOpenEmbedding.functor_isContinuous
  let R : (TopCat.of U).Sheaf RingCat := complexHolomorphicRingsOn Y U
  exact SheafOfModules.pushforward (F := F) (R := complexHolomorphicRings Y) (S := R) (𝟙 R)

/-- Restriction to an analytic open commutes with passage to the complex coefficient sheaf. -/
def complexAnalyticModuleRestrictScalarsIso :
    complexAnalyticModuleRestrict Y U ⋙ complexAnalyticModuleOnToComplexSheaf Y U ≅
      complexAnalyticModuleToComplexSheaf Y ⋙ OpenDerivedEvaluation.restrict U ℂ := by
  refine NatIso.ofComponents (fun F => ObjectProperty.isoMk _ ?_) ?_
  · refine NatIso.ofComponents (fun V => ModuleCat.isoMk (Iso.refl _) ?_) ?_
    · intro a
      ext m
      rfl
    · intro V W i
      ext m
      rfl
  · intro F G f
    apply Sheaf.hom_ext
    ext V m
    rfl

/-- The ordinary cohomology of the restricted holomorphic module, with its complex scalar
action, is the right derived evaluation of the ambient complex coefficient sheaf. -/
def complexAnalyticModuleOpenCohomologyIso (q : ℕ) :
    complexAnalyticModuleToComplexSheaf Y ⋙ (OpenDerivedEvaluation.evaluation U ℂ).rightDerived q ≅
      complexAnalyticModuleRestrict Y U ⋙
        (complexAnalyticModuleOnToComplexSheaf Y U ⋙ ordinaryCohomology (TopCat.of U) ℂ q) :=
  Functor.isoWhiskerLeft _ (OpenDerivedEvaluation.rightDerivedEvaluationIso U ℂ q) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (complexAnalyticModuleRestrictScalarsIso Y U).symm _ ≪≫
    Functor.associator _ _ _

end Langlands.Cohomology.ArtinComparison
