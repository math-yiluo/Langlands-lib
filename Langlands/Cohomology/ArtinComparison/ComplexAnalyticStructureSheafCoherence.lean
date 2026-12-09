import Langlands.Cohomology.ArtinComparison.ComplexPointAnalytification
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation

/-! # Coherence of the holomorphic structure sheaf on smooth complex schemes -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- Oka coherence for the sheaf of holomorphic functions on the complex points
of a smooth scheme over `ℂ`. -/
def ComplexAnalyticStructureSheafCoherenceStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [Smooth Y.hom],
    (SheafOfModules.unit (complexHolomorphicRings Y)).IsCoherent

end Langlands.Cohomology.ArtinComparison
