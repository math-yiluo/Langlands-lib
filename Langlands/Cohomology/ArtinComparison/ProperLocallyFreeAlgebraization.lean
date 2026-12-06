import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules

/-! # Finite locally free holomorphic modules on proper complex schemes are algebraic -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- **Holomorphic vector bundles come from coherent modules** (essential surjectivity in
proper GAGA, for locally free sheaves). On the complex points of a smooth proper complex
scheme `R`, every finite locally free sheaf of modules `M` over the holomorphic functions is
isomorphic to the analytification of a sheaf of modules of finite presentation on `R`. -/
def ProperAnalyticLocallyFreeAlgebraizationStatement : Prop :=
  ∀ (R : Over (Spec (.of ℂ))) [Smooth R.hom] [IsProper R.hom]
    (M : SheafOfModules.{0} (complexHolomorphicRings R)),
    IsFiniteLocallyFreeModule M →
    ∃ F : R.left.Modules, SheafOfModules.IsFinitePresentation.{0} F ∧
      Nonempty ((complexModuleAnalytification R).obj F ≅ M)

end Langlands.Cohomology.ArtinComparison
