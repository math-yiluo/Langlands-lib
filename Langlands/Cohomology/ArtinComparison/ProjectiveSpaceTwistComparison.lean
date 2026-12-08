import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison
import StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic
import StacksFrontier.AlgebraicGeometry.TwistInvertibleOverBase.Basic

/-! # The direct-image comparison on the nonnegative twists of relative projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.Ample Stacks.AmpleProjectiveImmersion

namespace Langlands.Cohomology.ArtinComparison

/-- Let `Y` be a reduced affine complex scheme of finite type and `π : ℙⁿ_Y ⟶ Y` the projection.
For every `d ≥ 0`, the direct-image comparison `(π_* 𝒪(d))ᵃⁿ ⟶ πᵃⁿ_* (𝒪(d)ᵃⁿ)` is an
isomorphism, where `𝒪(d)` is the `d`-th tensor power of the twisting sheaf `𝒪(1)` of `ℙⁿ_Y`.
Over an open `V` of `Y(ℂ)`, both sides are the homogeneous polynomials of degree `d` in the
homogeneous coordinates with holomorphic coefficients on `V`. For `Y` a point and in degree
zero this is part of Serre, *Géométrie algébrique et géométrie analytique*, n° 13, Lemme 5
(printed p. 21); the relative form is the twist case of SGA 1, Exposé XII, Théorème 4.2. -/
def ProjectiveSpaceTwistComparisonStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (n d : ℕ),
      IsIso ((complexModuleDirectImageComparison (complexProjectiveSpaceProjection n Y)).app
        (tensorPowModule (projectiveSpaceOver n Y.left) (projectiveSpaceTwistingSheaf n Y.left)
          (d : ℤ)))

end Langlands.Cohomology.ArtinComparison
