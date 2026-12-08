import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation

/-! # Degree-zero direct-image comparison for closed immersions with reduced source -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- The direct-image comparison `(i_* F)ᵃⁿ ⟶ iᵃⁿ_* Fᵃⁿ` is an isomorphism for a closed
immersion `i : X ⟶ P` of complex schemes, with `X` reduced and `P` locally of finite type,
and a coherent module `F` on `X`. This is the closed-immersion case of SGA 1, Exposé XII,
Théorème 4.2, in degree zero. -/
def ClosedImmersionModuleDirectImageComparisonStatement : Prop :=
  ∀ (X P : Over (Spec (.of ℂ))) [IsReduced X.left] [LocallyOfFiniteType P.hom] (i : X ⟶ P),
    IsClosedImmersion i.left → ∀ F : X.left.Modules,
      F.IsCoherent → IsIso ((complexModuleDirectImageComparison i).app F)

end Langlands.Cohomology.ArtinComparison
