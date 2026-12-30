import Langlands.Stabilization.Elliptic.RegularExpansionReduction
import Langlands.Stabilization.Elliptic.RegularInnerFormProof
import Langlands.Stabilization.Elliptic.RegularFibreCountProof
import Langlands.Stabilization.Elliptic.GlobalObstructionProof

namespace Langlands.Stabilization.Elliptic

/-- The classwise and global regular elliptic κ-expansions, assuming the two torus dualities. -/
theorem regularExpansion : RegularExpansionStatement :=
  regularExpansion_of_inputs regularInnerForm regularFibreCount globalObstruction

end Langlands.Stabilization.Elliptic
