import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules

/-! # Holomorphic vector bundles on proper complex schemes are quotients of algebraic ones -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- **Holomorphic vector bundles are quotients of algebraic vector bundles** (the analytic
Theorem A in the form used for GAGA). On the complex points of a smooth proper complex scheme
`R`, every finite locally free sheaf of modules `M` over the holomorphic functions is the target
of an epimorphism from the analytification of a finite locally free sheaf of modules on `R`. -/
def ProperAnalyticLocallyFreeQuotientStatement : Prop :=
  ∀ (R : Over (Spec (.of ℂ))) [Smooth R.hom] [IsProper R.hom]
    (M : SheafOfModules.{0} (complexHolomorphicRings R)),
    IsFiniteLocallyFreeModule M →
    ∃ (E : R.left.Modules) (p : (complexModuleAnalytification R).obj E ⟶ M),
      IsFiniteLocallyFreeModule E ∧ Epi p

end Langlands.Cohomology.ArtinComparison
