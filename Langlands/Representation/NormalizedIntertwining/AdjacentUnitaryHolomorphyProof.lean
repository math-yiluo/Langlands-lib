import Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.AdjointProof
import Langlands.Representation.NormalizedIntertwining.CocycleProof

/-! # Holomorphy for an adjacent block exchange on the unitary axis -/

namespace Langlands.NormalizedIntertwining

universe uF uV

private theorem adjacentInverse_of_cocycle
    (hcoc : NormalizedCocycleStatement.{uF, uV}) :
    NormalizedAdjacentInverseStatement.{uF, uV} := by
  intro p hp F ψ ν N B π hπ i j _
  exact hcoc p F ψ ν N B π hπ (Equiv.swap i j) (Equiv.swap i j)

/-- For irreducible admissible unitarizable blocks, the normalized operator
exchanging two adjacent blocks is holomorphic where their parameters have
equal real parts. -/
theorem adjacentUnitaryHolomorphy : AdjacentUnitaryHolomorphyStatement.{uF, uV} :=
  adjacentUnitaryHolomorphy_of_adjoint_inverse adjoint
    (adjacentInverse_of_cocycle normalizedCocycle)

end Langlands.NormalizedIntertwining
