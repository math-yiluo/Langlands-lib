import Langlands.Covering.KazhdanPatterson.KPThetaFixedInfiniteFactorImageReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteProof

universe u

namespace Langlands.KazhdanPatterson

/-- For a fixed infinite factor, one finite exceptional tensor image contains
the residues of all sections spherical away from the prescribed set. -/
theorem kpThetaFixedInfiniteFactorImage : KPThetaFixedInfiniteFactorImageStatement.{u} :=
  kpThetaFixedInfiniteFactorImage_of_inputs.{u}
    kpExceptionalGlobalKernelKFinite.{u} kpEisensteinContinuationKFinite.{u}

end Langlands.KazhdanPatterson
