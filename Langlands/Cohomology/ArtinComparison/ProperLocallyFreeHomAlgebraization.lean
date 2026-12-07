import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules

/-! # Morphisms between analytified vector bundles on proper complex schemes are algebraic -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- **Morphisms between analytified algebraic vector bundles are algebraic** (full faithfulness
of analytification in proper GAGA, for finite locally free sheaves). On a smooth proper complex
scheme `R`, every morphism between the analytifications of two finite locally free sheaves of
modules is the analytification of a morphism of sheaves of modules on `R`. -/
def ProperAnalyticLocallyFreeHomAlgebraizationStatement : Prop :=
  ∀ (R : Over (Spec (.of ℂ))) [Smooth R.hom] [IsProper R.hom] (E E' : R.left.Modules),
    IsFiniteLocallyFreeModule E → IsFiniteLocallyFreeModule E' →
    ∀ ψ : (complexModuleAnalytification R).obj E ⟶ (complexModuleAnalytification R).obj E',
      ∃ φ : E ⟶ E', (complexModuleAnalytification R).map φ = ψ

end Langlands.Cohomology.ArtinComparison
