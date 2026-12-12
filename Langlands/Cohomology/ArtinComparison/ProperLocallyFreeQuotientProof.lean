import Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescentProof
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeAlgebraizationProof
import Langlands.Cohomology.ArtinComparison.ProjectiveModificationAlgebraization
import Langlands.Cohomology.ArtinComparison.ProjectiveModuleDirectImageComparisonProof
import Langlands.Cohomology.ArtinComparison.ReducedProjectiveModification

/-! # Quotients of analytic vector bundles on smooth proper schemes -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

theorem properAnalyticLocallyFreeQuotient_of_analyticInputs
    (algebraize : ProjectiveAnalyticLocallyFreeAlgebraizationStatement)
    (compare : ProjectiveModuleDirectImageComparisonStatement) :
    ProperAnalyticLocallyFreeQuotientStatement := by
  refine properAnalyticLocallyFreeQuotient_of_projective algebraize compare
    analyticLocallyFreeDescent ?_
  intro X _ _
  have : IsNormal (Spec (.of ℂ)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed ℂ)
  have : IsNormal X.left := isNormal_of_smooth X.hom
  obtain ⟨Y, p, hred, hprojY, hprojp, hp⟩ :=
    exists_projectiveModification_isIso_c X.hom
  exact ⟨Over.mk (p ≫ X.hom), Over.homMk p rfl, hred, hprojY, hprojp, hp⟩

theorem properAnalyticLocallyFreeQuotient_of_algebraization
    (algebraize : ProjectiveAnalyticLocallyFreeAlgebraizationStatement) :
    ProperAnalyticLocallyFreeQuotientStatement :=
  properAnalyticLocallyFreeQuotient_of_analyticInputs algebraize
    projectiveModuleDirectImageComparison

/-- Analytic Theorem A for finite locally free modules on smooth proper complex schemes:
every finite locally free analytic module is a quotient of the analytification of a finite
locally free algebraic module. -/
theorem properAnalyticLocallyFreeQuotient : ProperAnalyticLocallyFreeQuotientStatement :=
  properAnalyticLocallyFreeQuotient_of_algebraization projectiveAnalyticLocallyFreeAlgebraization

end Langlands.Cohomology.ArtinComparison
