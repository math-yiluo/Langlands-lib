import Langlands.Global.AdelicSpectralTransformInputs
import Langlands.Global.AdelicSymmetricFamilyDensity
import Langlands.Global.LocalWavePacketMainTermFamilyProof
import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.AdelicInducedRestrictionMemLp
import Langlands.Global.AdelicIntertwiningRepresentativeProof

/-! # Density of the smooth compactly supported families in Arthur's space

The conditional density theorem `symmetricFamilyDensityBridge` is applied to the Library proofs
of its five premises: unitarity of the continued intertwining operators on the imaginary axis,
the cocycle relation in universe `0`, the finite square-integrable expansions of the
intertwining operators, square integrability of the restrictions of induced forms, and
independence of the intertwining operators from the Weyl representatives. -/

namespace Langlands.Global

/-- Density of the smooth compactly supported families in Arthur's space `L̂` (Arthur 2005, §7;
the symmetrization of a single-component family follows Delorme 2023, §6, proof of Lemma 6.2). -/
theorem symmetricFamilyDensity : SymmetricFamilyDensityStatement :=
  symmetricFamilyDensityBridge MainTermFamily.intertwiningImaginaryUnitarity intertwiningCocycle
    MainTermFamily.intertwiningSquareIntegrableExpansion inducedRestrictionMemLp
    intertwiningRepresentativeIndependence

end Langlands.Global
