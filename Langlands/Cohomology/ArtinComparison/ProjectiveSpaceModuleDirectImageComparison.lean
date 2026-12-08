import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Degree-zero direct-image comparison for relative projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- Relative projective space `ℙⁿ_Y` over a complex scheme `Y`, as a complex scheme through
its projection to `Y`. -/
def complexProjectiveSpace (n : ℕ) (Y : Over (Spec (.of ℂ))) : Over (Spec (.of ℂ)) :=
  Over.mk ((projectiveSpaceOver n Y.left ↘ Y.left) ≫ Y.hom)

/-- The projection `ℙⁿ_Y ⟶ Y`, as a morphism of complex schemes. -/
def complexProjectiveSpaceProjection (n : ℕ) (Y : Over (Spec (.of ℂ))) :
    complexProjectiveSpace n Y ⟶ Y :=
  Over.homMk (projectiveSpaceOver n Y.left ↘ Y.left) rfl

/-- The direct-image comparison `(π_* F)ᵃⁿ ⟶ πᵃⁿ_* Fᵃⁿ` is an isomorphism for the projection
`π : ℙⁿ_Y ⟶ Y` over a reduced complex scheme `Y` locally of finite type and a coherent module
`F` on `ℙⁿ_Y`. This is the projective-space case of SGA 1, Exposé XII, Théorème 4.2, in
degree zero. -/
def ProjectiveSpaceModuleDirectImageComparisonStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [IsReduced Y.left] [LocallyOfFiniteType Y.hom] (n : ℕ)
    (F : (complexProjectiveSpace n Y).left.Modules), F.IsCoherent →
      IsIso ((complexModuleDirectImageComparison (complexProjectiveSpaceProjection n Y)).app F)

end Langlands.Cohomology.ArtinComparison
