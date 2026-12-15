import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.AdjointProof
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.TemperedStrictHolomorphyProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- Holomorphy and nonvanishing of normalized intertwining operators for tempered
blocks at parameters with nonnegative real gaps on inversions (MW §I.1 (2)). -/
theorem temperedHolomorphy : TemperedHolomorphyStatement.{uF, uV} :=
  temperedHolomorphyReduction
    normalizedCocycle
    unnormalizedPresentationExistence_proof inversionPairFactorsExistence
    (adjacentUnitaryHolomorphy_of_adjoint_inverse adjoint (by
      intro p hp F ψ ν N B π hπ i j _
      exact normalizedCocycle p F ψ ν N B π hπ (Equiv.swap i j) (Equiv.swap i j)))
    temperedStrictHolomorphy

end Langlands.NormalizedIntertwining
