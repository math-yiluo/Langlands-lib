import Langlands.Ngo.LieRegularGeometric
import Langlands.GroupScheme.StabilizerDimensionProof
import Langlands.Ngo.LieRegularRank
import Langlands.Ngo.ChevalleyDominance

/-! # Comparing the two dimension tests for regularity -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

/-- Compare the stabilizer dimension of a one-point family with regularity at its image. -/
theorem lieRegularGeometric : LieRegularGeometricStatement.{u} := by
  intro k _ G _ p b T _ x t
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  dsimp only
  rw [fibreDimension b x t]
  refine ⟨Iff.rfl, fun h => lieRegular_subset p b h, ?_⟩
  intro hp hb
  change x.left t ∈ (lieRegular p b : Set _) ↔ x.left t ∈ lieRegularSet p b
  have hlb := rank_le_stabilizerDimension_of_dominance p b hb (Chevalley.dominance p hp)
  have hopen := isOpen_lieRegularSet_of_rank_le p b hlb
  rw [lieRegular_eq_of_isOpen p b hopen]

end Langlands.Ngo
