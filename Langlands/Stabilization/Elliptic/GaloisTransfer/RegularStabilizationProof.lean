import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularStabilizationReductionProof
import Langlands.Stabilization.Elliptic.RegularInnerFormProof
import Langlands.Stabilization.Elliptic.RegularExpansionProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairExistenceProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondenceProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularCoefficientProof

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

/-- Both finite support assertions and the unstarred regular elliptic identity
for matching adelic tests, assuming the two torus dualities. -/
theorem regularStabilization : RegularStabilizationStatement :=
  regularStabilizationReduction regularInnerForm regularExpansion
    endoscopicPairExistence endoscopicPairCorrespondence regularCoefficient

end Langlands.Stabilization.Elliptic.GaloisTransfer
