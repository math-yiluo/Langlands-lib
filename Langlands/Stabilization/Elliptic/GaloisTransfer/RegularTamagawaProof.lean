import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTamagawaReductionProof
import Langlands.Stabilization.Elliptic.RegularOrbitalDataProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularCoefficientProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularStabilizationProof

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

/-- The regular elliptic identity in the Tamagawa convention, under the named
torus duality and volume hypotheses. -/
theorem regularTamagawa : RegularTamagawaStatement :=
  regularTamagawaReduction regularOrbitalData regularCoefficient regularStabilization

end Langlands.Stabilization.Elliptic.GaloisTransfer
