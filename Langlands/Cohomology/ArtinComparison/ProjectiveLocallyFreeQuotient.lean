import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Holomorphic vector bundles on projective complex schemes are quotients of algebraic ones -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- **Holomorphic vector bundles on reduced projective complex schemes are quotients of
algebraic vector bundles** (Serre's analytic Theorem A, in the form used in the proof of projective
GAGA). On the complex points of a reduced projective complex scheme `X`, every finite locally free
sheaf of modules `M` over the holomorphic functions is the target of an epimorphism from the
analytification of a finite locally free sheaf of modules on `X`. -/
def ProjectiveAnalyticLocallyFreeQuotientStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [IsReduced X.left], IsProjectiveMorphism X.hom →
    ∀ M : SheafOfModules.{0} (complexHolomorphicRings X), IsFiniteLocallyFreeModule M →
      ∃ (E : X.left.Modules) (p : (complexModuleAnalytification X).obj E ⟶ M),
        IsFiniteLocallyFreeModule E ∧ Epi p

end Langlands.Cohomology.ArtinComparison
