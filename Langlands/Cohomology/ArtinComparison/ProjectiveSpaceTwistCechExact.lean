import Langlands.Cohomology.ArtinComparison.LocalCechExactness
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceStandardCover
import StacksFrontier.AlgebraicGeometry.TwistInvertibleOverBase.Basic

/-! # Local Čech exactness of the analytic twisting sheaves on relative projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.Ample Stacks.AmpleProjectiveImmersion

namespace Langlands.Cohomology.ArtinComparison

/-- Let `Y` be a reduced affine complex scheme of finite type, `π : ℙⁿ_Y ⟶ Y` the projection and
`d ≥ 0`. The Čech complexes of `𝒪(d)ᵃⁿ` for the cover of `ℙⁿ_Y(ℂ)` by the complex points of the
standard opens `D₊(x₀), …, D₊(xₙ)` are exact in positive degrees locally over `Yᵃⁿ`: for every open
`V ⊆ Yᵃⁿ`, every point `b ∈ V` and every Čech cocycle of degree `q + 1` of `𝒪(d)ᵃⁿ` over
`(πᵃⁿ)⁻¹(V)`, there is an open `b ∈ V' ⊆ V` over whose preimage the cocycle is a coboundary.

This is the computation in case 1) of the proof of Grothendieck, SGA 1, Exposé XII,
Théorème 4.2. Let `V'` be the trace on `Yᵃⁿ` of a small open ball around `b`, for an embedding
of `Yᵃⁿ` as a closed analytic subset of some `ℂᴺ`. Then `(πᵃⁿ)⁻¹(V')` is `V' × ℙⁿ(ℂ)`, and the
finite intersections of the standard opens in it are Stein. So the Čech complex computes
`Hᵠ⁺¹(V' × ℙⁿ(ℂ), 𝒪(d)ᵃⁿ)`, and an expansion of its cochains in Laurent series in the homogeneous
coordinates shows that it is exact in positive degrees. SGA 1 does this for `𝒪` over a ball, and
Serre's GAGA, footnote (4) to n° 13, for `𝒪` on `ℙⁿ(ℂ)`. For `𝒪(d)` with `d ≥ 0` the monomials of
degree `d` take the place of those of degree `0`. -/
def ProjectiveSpaceTwistCechExactStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (n q : ℕ) (d : ℤ), 0 ≤ d →
      IsLocallyCechExact
        ((complexModuleAnalytification (complexProjectiveSpace n Y)).obj
          (tensorPowModule (projectiveSpaceOver n Y.left)
            (projectiveSpaceTwistingSheaf n Y.left) d)).val.presheaf
        (complexPointMap (complexProjectiveSpaceProjection n Y))
        (complexProjectiveSpaceStandardOpen n Y) q

end Langlands.Cohomology.ArtinComparison
