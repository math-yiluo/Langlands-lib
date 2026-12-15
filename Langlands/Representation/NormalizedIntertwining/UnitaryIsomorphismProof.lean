import Langlands.Representation.NormalizedIntertwining.UnitaryIsomorphismReductionProof
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.AdjointProof
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- Holomorphy and bijectivity of normalized intertwining operators for unitarizable
blocks at parameters with zero real gaps on inversions (MW §I.1 (3)). -/
theorem unitaryIsomorphism : UnitaryIsomorphismStatement.{uF, uV} :=
  unitaryIsomorphismReduction
    normalizedCocycle
    unnormalizedPresentationExistence_proof inversionPairFactorsExistence
    (adjacentUnitaryHolomorphy_of_adjoint_inverse adjoint (by
      intro p hp F ψ ν N B π hπ i j _
      exact normalizedCocycle p F ψ ν N B π hπ (Equiv.swap i j) (Equiv.swap i j)))

end Langlands.NormalizedIntertwining
