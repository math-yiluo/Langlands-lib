import Langlands.Cohomology.ArtinComparison.ProjectiveModuleDirectImageComparison
import Langlands.Cohomology.ArtinComparison.ClosedImmersionModuleDirectImageComparison
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison
import Langlands.Cohomology.ArtinComparison.ComplexModuleDirectImageComposition
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent

/-! # Reduction of the projective comparison to closed immersions and projective space -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- The degree-zero direct-image comparison for H-projective morphisms of reduced complex
schemes follows from the cases of closed immersions with reduced source and of the projection
from relative projective space over a reduced base, as in SGA 1, Exposé XII, 4.2. -/
theorem projectiveModuleDirectImageComparison_of_closedImmersion_of_projectiveSpace
    (hi : ClosedImmersionModuleDirectImageComparisonStatement)
    (hp : ProjectiveSpaceModuleDirectImageComparisonStatement) :
    ProjectiveModuleDirectImageComparisonStatement := by
  intro X Y _ _ _ _ f hf F hF
  obtain ⟨n, i, hiC, hfac⟩ := hf
  let i' : X ⟶ complexProjectiveSpace n Y := Over.homMk i (by
    change i ≫ (projectiveSpaceOver n Y.left ↘ Y.left) ≫ Y.hom = X.hom
    rw [← Category.assoc, hfac, Over.w f])
  have hfac' : f = i' ≫ complexProjectiveSpaceProjection n Y :=
    Over.OverMorphism.ext hfac.symm
  rw [hfac']
  have : IsClosedImmersion i'.left := hiC
  have : F.IsCoherent := hF
  have := isProper_projectiveSpaceOver n Y.left
  have : LocallyOfFiniteType (complexProjectiveSpace n Y).hom := by
    change LocallyOfFiniteType ((projectiveSpaceOver n Y.left ↘ Y.left) ≫ Y.hom)
    infer_instance
  have : IsLocallyNoetherian (complexProjectiveSpace n Y).left :=
    LocallyOfFiniteType.isLocallyNoetherian (complexProjectiveSpace n Y).hom
  exact isIso_complexModuleDirectImageComparison_comp_app i' _ F
    (hi X (complexProjectiveSpace n Y) i' hiC F hF)
    (hp Y n _ (isCoherent_pushforward_of_isClosedImmersion i'.left F))

end Langlands.Cohomology.ArtinComparison
