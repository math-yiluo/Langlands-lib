import Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientReductionProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningExistenceProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningSimpleDivisorProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCocycleProof
import Langlands.Global.Factors.HeckeCompletedLFunctionPoles

namespace Langlands.KazhdanPatterson

universe u

/-- Height-weighted cancellation of the two regular representatives on an active root divisor. -/
theorem kpIntertwiningDivisorPairing : KPIntertwiningDivisorPairingStatement.{u} := by
  have hEx := kpNormalizedIntertwiningExistence.{u}
  exact kpIntertwiningDivisorPairingStatement_of_inputs
    Langlands.Global.heckeCompletedLFunctionPoles_proof
    (kpNormalizedIntertwiningCoefficientReduction hEx)
    (kpNormalizedCoefficientDivisorStatement_of_operators hEx
      (kpNormalizedIntertwiningDivisorStatement_of_inputs
        kpNormalizedIntertwiningSimpleDivisor kpNormalizedIntertwiningCocycle))

end Langlands.KazhdanPatterson
