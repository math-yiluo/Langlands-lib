import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules

/-! # Local freeness descends along complex analytification -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- **Local freeness descends along analytification.** On a smooth complex scheme `R`, a
sheaf of modules `F` of finite presentation whose analytification is finite locally free over
the holomorphic functions on `R(ℂ)` is itself finite locally free. -/
def AnalyticLocallyFreeDescentStatement : Prop :=
  ∀ (R : Over (Spec (.of ℂ))) [Smooth R.hom] (F : R.left.Modules),
    SheafOfModules.IsFinitePresentation.{0} F →
    IsFiniteLocallyFreeModule ((complexModuleAnalytification R).obj F) →
    IsFiniteLocallyFreeModule F

end Langlands.Cohomology.ArtinComparison
