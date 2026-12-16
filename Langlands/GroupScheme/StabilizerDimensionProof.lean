import Langlands.GroupScheme.StabilizerDimension
import Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestrictionProof

/-! # Comparing the dimensions of a stabilizer and its residue-field fibre -/

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestriction

namespace Langlands.GroupScheme.ActionStabilizer

/-- Over a one-point scheme the stabilizer has the dimension of the residue-field fibre
at the image of the unique point. -/
theorem fibreDimension : FibreDimensionStatement.{u} := by
  intro S G Z T _ _ b x t
  let f := (stabProj b).left
  let q := pullback.snd f x.left
  have he : IsHomeomorph (q.fiberι t) := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨(q.fiberι t).isEmbedding, ?_⟩
    rw [← Set.range_eq_univ, Scheme.Hom.range_fiberι]
    exact Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  exact (IsHomeomorph.topologicalKrullDim_eq _ he).symm.trans
    (topologicalKrullDim_fiber_of_isPullback (IsPullback.of_hasPullback f x.left) t)

end Langlands.GroupScheme.ActionStabilizer
