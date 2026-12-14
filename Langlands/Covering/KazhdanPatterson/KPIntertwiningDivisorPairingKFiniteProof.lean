import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningKFiniteStatement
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

/-- The height-weighted pairing on positive-root divisors for compact-finite sections. -/
theorem kpIntertwiningDivisorPairingKFinite :
    KPIntertwiningDivisorPairingKFiniteStatement.{u} := by
  have hEx := kpNormalizedIntertwiningExistence.{u}
  have hPair := kpIntertwiningDivisorPairingStatement_of_inputs
    Langlands.Global.heckeCompletedLFunctionPoles_proof
    (kpNormalizedIntertwiningCoefficientReduction hEx)
    (kpNormalizedCoefficientDivisorStatement_of_operators hEx
      (kpNormalizedIntertwiningDivisorStatement_of_inputs
        kpNormalizedIntertwiningSimpleDivisor kpNormalizedIntertwiningCocycle))
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
    μ hμ ω l hω hl i j hij χ hχ S w f hf
  exact hPair K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
    μ hμ ω l hω hl i j hij χ hχ w f hf.1

end Langlands.KazhdanPatterson
