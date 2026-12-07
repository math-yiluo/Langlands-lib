import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Algebraic models for holomorphic vector bundles on projective complex schemes -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- Existence in projective GAGA, applied to finite locally free analytic modules
on reduced projective complex schemes. -/
def ProjectiveAnalyticLocallyFreeAlgebraizationStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [IsReduced X.left], IsProjectiveMorphism X.hom →
    ∀ M : SheafOfModules.{0} (complexHolomorphicRings X), IsFiniteLocallyFreeModule M →
      ∃ F : X.left.Modules, F.IsCoherent ∧
        Nonempty ((complexModuleAnalytification X).obj F ≅ M)

end Langlands.Cohomology.ArtinComparison
