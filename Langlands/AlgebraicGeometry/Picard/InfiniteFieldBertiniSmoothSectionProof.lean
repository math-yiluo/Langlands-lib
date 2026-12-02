import Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionReduction
import Langlands.RingTheory.Smooth.HypersurfaceJacobianSmoothProof
import Langlands.RingTheory.Smooth.JetGeneratingGeneralSectionProof

/-! # Bertini's theorem over an infinite field, ample-bundle form

This module proves `Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionStatement`
by applying the reduction `infiniteFieldBertiniSmoothSectionReduction` to the Jacobian criterion
for a hypersurface (`Langlands.RingTheory.HypersurfaceJacobianSmooth.hypersurfaceJacobianSmooth`)
and to the nonvanishing of the differential of a general linear combination of jet-generating
functions (`Langlands.RingTheory.jetGeneratingGeneralSection`). -/

universe u

namespace Langlands.AlgebraicGeometry.Picard

/-- If `X` is smooth of relative dimension `d + 1` and proper over an infinite field `k` and `L`
is an ample line bundle on `X`, then some section `s` of
a positive tensor power of `L` has vanishing locus the image of a closed immersion `Y ⟶ X` with
`Y` smooth of relative dimension `d` over `k`. -/
theorem infiniteFieldBertiniSmoothSection : InfiniteFieldBertiniSmoothSectionStatement.{u} :=
  infiniteFieldBertiniSmoothSectionReduction
    Langlands.RingTheory.HypersurfaceJacobianSmooth.hypersurfaceJacobianSmooth
    Langlands.RingTheory.jetGeneratingGeneralSection

end Langlands.AlgebraicGeometry.Picard
