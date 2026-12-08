import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison
import StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic
import StacksFrontier.AlgebraicGeometry.TwistInvertibleOverBase.Basic

/-! # Analytic direct images of high twists of an epimorphism on relative projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.RelativeSerreVanishing Stacks.AmpleProjectiveImmersion

namespace Langlands.Cohomology.ArtinComparison

/-- Let `Y` be a reduced affine complex scheme of finite type, `π : ℙⁿ_Y ⟶ Y` the projection
and `p : G ⟶ F` an epimorphism of coherent modules on `ℙⁿ_Y`. For all large `k`, the direct
image along `πᵃⁿ` of the analytification of the twist `p(k) : G(k) ⟶ F(k)` is an
epimorphism. This follows from SGA 1, Exposé XII, Théorème 4.2 in degree one together with
Serre vanishing on `ℙⁿ_Y` over the affine base `Y`. -/
def ProjectiveSpaceAnalyticTwistEpiStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (n : ℕ) {G F : (complexProjectiveSpace n Y).left.Modules} (p : G ⟶ F),
      G.IsCoherent → F.IsCoherent → Epi p →
        ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k →
          Epi ((complexModulePushforward (complexProjectiveSpaceProjection n Y)).map
            ((complexModuleAnalytification (complexProjectiveSpace n Y)).map
              ((twistFunctor (projectiveSpaceTwistingSheaf n Y.left) k).map p)))

end Langlands.Cohomology.ArtinComparison
