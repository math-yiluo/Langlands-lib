import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Morphisms between analytified vector bundles on projective complex schemes are algebraic -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- **Morphisms between analytified algebraic vector bundles on reduced projective complex
schemes are algebraic** (full faithfulness in projective GAGA, for finite locally free sheaves).
On a reduced projective complex scheme `X`, every morphism between the analytifications of two
finite locally free sheaves of modules is the analytification of a morphism of sheaves of modules
on `X`. -/
def ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [IsReduced X.left], IsProjectiveMorphism X.hom →
    ∀ (E E' : X.left.Modules), IsFiniteLocallyFreeModule E → IsFiniteLocallyFreeModule E' →
      ∀ ψ : (complexModuleAnalytification X).obj E ⟶ (complexModuleAnalytification X).obj E',
        ∃ φ : E ⟶ E', (complexModuleAnalytification X).map φ = ψ

end Langlands.Cohomology.ArtinComparison
