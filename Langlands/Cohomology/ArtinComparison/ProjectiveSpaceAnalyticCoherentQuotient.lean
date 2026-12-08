import Langlands.Cohomology.ArtinComparison.ComplexPointAnalytification
import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison

/-! # Coherent analytic sheaves on complex projective space are quotients of algebraic
vector bundles -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- **Coherent analytic sheaves on complex projective space are quotients of analytified
algebraic vector bundles** (Serre's analytic Theorem A on `ℙⁿ(ℂ)`). For every `n` and every
coherent sheaf of modules `F` over the holomorphic functions on the complex points of projective
space `ℙⁿ` over `Spec ℂ`, there is an epimorphism onto `F` from the analytification of a finite
locally free sheaf of modules on `ℙⁿ`. -/
def ProjectiveSpaceAnalyticCoherentQuotientStatement : Prop :=
  ∀ (n : ℕ)
    (F : SheafOfModules.{0} (complexHolomorphicRings (complexProjectiveSpace n complexBasePoint))),
    F.IsCoherent →
      ∃ (E : (complexProjectiveSpace n complexBasePoint).left.Modules)
        (p : (complexModuleAnalytification (complexProjectiveSpace n complexBasePoint)).obj E ⟶
          F),
        IsFiniteLocallyFreeModule E ∧ Epi p

end Langlands.Cohomology.ArtinComparison
