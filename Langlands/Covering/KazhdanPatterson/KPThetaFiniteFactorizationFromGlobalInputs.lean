import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentFromResidueInputs
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteLocalTypeProof

/-!
# Finite exceptional factorization from global analytic inputs

The global kernel comparison and meromorphic continuation give single-place isotypy.
Together with the local image properties, this gives the finite restricted tensor
factorization in Kazhdan and Patterson, *Metaplectic forms*, Theorem II.2.1.
-/

namespace Langlands.KazhdanPatterson

universe u

/-- The kernel comparison and continuation imply finite restricted tensor factorization
of the exceptional Eisenstein residue. -/
def KPThetaFiniteFactorizationFromGlobalInputs : Prop :=
  KPExceptionalGlobalKernelStatement.{u} → KPEisensteinContinuationStatement.{u} →
    KPThetaFiniteFactorizationStatement.{u}

theorem kpThetaFiniteFactorizationFromGlobalInputs : KPThetaFiniteFactorizationFromGlobalInputs.{u} := by
  intro hK hC
  exact kpThetaFiniteFactorizationFromLocal
    (kpThetaFiniteComponentFromGlobalKernelAndContinuation hK hC) kpThetaFiniteLocalTypeStatement

end Langlands.KazhdanPatterson
