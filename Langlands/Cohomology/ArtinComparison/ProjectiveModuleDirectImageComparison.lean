import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Degree-zero direct-image comparison for projective complex morphisms -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- Degree zero of SGA 1, Exposé XII, Théorème 4.2, for projective morphisms between
reduced complex schemes locally of finite type. -/
def ProjectiveModuleDirectImageComparisonStatement : Prop :=
  ∀ (X Y : Over (Spec (.of ℂ))) [IsReduced X.left] [IsReduced Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (f : X ⟶ Y),
    IsProjectiveMorphism f.left → ∀ F : X.left.Modules,
      F.IsCoherent → IsIso ((complexModuleDirectImageComparison f).app F)

end Langlands.Cohomology.ArtinComparison
