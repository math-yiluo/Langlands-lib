import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic

/-! # Locality on the base of the direct-image comparison for relative projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- Let `Y` be a reduced complex scheme locally of finite type, `π : ℙⁿ_Y ⟶ Y` the projection and
`F` a module on `ℙⁿ_Y`. If for every affine open `U ⊆ Y` the direct-image comparison of the
projection `ℙⁿ_U ⟶ U` is invertible at the restriction of `F` to `ℙⁿ_U`, then the comparison
`(π_* F)ᵃⁿ ⟶ πᵃⁿ_* (Fᵃⁿ)` is invertible. Here `U` is a complex scheme through
`U ⟶ Y ⟶ Spec ℂ`, and the restriction is the pullback along `ℙⁿ_U ⟶ ℙⁿ_Y`, the base change
of the inclusion `U ⟶ Y`.

The comparison is a morphism of sheaves on `Y(ℂ)`, the sets `U(ℂ)` with `U` affine form an open
cover of `Y(ℂ)`, and on `U(ℂ)` the comparison restricts to the comparison for `ℙⁿ_U ⟶ U`: both
direct images and analytification commute with restriction to open subsets. -/
def ProjectiveSpaceComparisonLocalizationStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [IsReduced Y.left] [LocallyOfFiniteType Y.hom] (n : ℕ)
    (F : (complexProjectiveSpace n Y).left.Modules),
    (∀ U : Y.left.Opens, IsAffineOpen U →
      IsIso ((complexModuleDirectImageComparison
        (complexProjectiveSpaceProjection n (Over.mk (U.ι ≫ Y.hom)))).app
          ((Scheme.Modules.pullback (projectiveSpaceOverMap n U.ι)).obj F))) →
    IsIso ((complexModuleDirectImageComparison (complexProjectiveSpaceProjection n Y)).app F)

end Langlands.Cohomology.ArtinComparison
