import Langlands.GroupScheme.AffinePointTopology
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Group.GL.LocalFieldTopology

/-!
# Points of an affine group scheme over a totally disconnected ring

For an affine group scheme `G` over `Spec R` and a topological `R`-algebra `A`, the points
`G(A)` carry the topology induced by evaluating all global regular functions, and this
evaluation is a topological embedding into `Γ(G) → A`
(`Langlands.GroupScheme.isEmbedding_affinePointEvaluation`). A subspace of a product of totally
disconnected spaces is totally disconnected, so `G(A)` is totally disconnected when `A` is
(`affinePoints_totallyDisconnectedSpace`). In particular, for a number field `F` and an affine
group scheme `G` over `F`, the local points `G(F_v)` at every finite place `v` form a totally
disconnected space (`Langlands.Global.placeGroupPoints_totallyDisconnectedSpace`), since `F_v`
is a nonarchimedean local field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R))

/-- The points of an affine group scheme with coefficients in a totally disconnected algebra are
totally disconnected. -/
theorem affinePoints_totallyDisconnectedSpace [IsAffine G.X.left] (A : CommAlgCat.{u} R)
    [TopologicalSpace A] [TotallyDisconnectedSpace A] :
    TotallyDisconnectedSpace (G.affinePoints A) :=
  (totallyDisconnectedSpace_iff _).mpr <|
    isTotallyDisconnected_of_image (G.isEmbedding_affinePointEvaluation A).continuous.continuousOn
      (G.affinePointEvaluation_injective A) (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end Langlands.GroupScheme

namespace Langlands.Global

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- At a finite place `v` of a number field `F`, the local points `G(F_v)` of an affine group
scheme over `F` are totally disconnected. -/
theorem placeGroupPoints_totallyDisconnectedSpace [IsAffine G.X.left] (v : FinitePlace F) :
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  have := FiniteCompletion.isNonarchimedeanLocalField v
  have : TotallyDisconnectedSpace (placeCompletion F (.inr v)) :=
    Langlands.LocalFieldTopology.totallyDisconnectedSpace (FiniteCompletion F v)
  exact G.affinePoints_totallyDisconnectedSpace (placeCompletion F (.inr v))

end Langlands.Global
