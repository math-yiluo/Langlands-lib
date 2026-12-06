import Langlands.Representation.NormalizedIntertwining.AdjointReductionProof
import Langlands.Representation.NormalizedIntertwining.UnitaryPairFactorConjugationProof
import Langlands.Representation.NormalizedIntertwining.UnnormalizedAdjointProof

/-!
# Adjoint of normalized intertwining operators

The compact Hermitian adjoint identity follows from the unnormalized adjoint
identity and the conjugation formula for the local factors of unitary pairs.
-/

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The compact Hermitian adjoint identity for the normalized intertwining operators. -/
theorem adjoint : AdjointStatement.{uF, uV} :=
  adjointReduction (unnormalizedAdjoint.{uF, max uF uV})
    (unitaryPairFactorConjugationProof.{uF, uV})

end Langlands.NormalizedIntertwining
