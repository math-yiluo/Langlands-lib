import Langlands.Global.BoundedWavePacketReduction
import Langlands.Global.BoundedWavePacketGeometricInputsProof
import Langlands.Global.InducedInnerProductSesquilinearProof
import Langlands.Global.AdelicLocalWavePacketProof
import Langlands.Global.LocalWavePacketNormBoundReduction
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.AdelicInducedInnerProductGramProof

/-! # Lapid's Lemma 10 for bounded wave packets

`boundedWavePacket` proves `BoundedWavePacketStatement` (E. Lapid 2011, Lemma 10, p.329): the
inner product formula (4) and the norm bound (19) for wave packets of Eisenstein series with
measurable, bounded, compactly supported coefficients. It applies the reduction
`boundedWavePacket_of_local` to the Library theorems for its five premises; the norm bound (19)
for smooth wave packets is the reduction `localWavePacketNormBoundReduction` applied to Library
theorems. -/

namespace Langlands.Global

/-- Lapid's Lemma 10 (Lapid 2011, p.329): for wave packets with measurable, bounded, compactly
supported coefficients, the inner product formula (4) and the norm bound (19). -/
theorem boundedWavePacket : BoundedWavePacketStatement :=
  boundedWavePacket_of_local localWavePacketInnerProduct
    (localWavePacketNormBoundReduction localWavePacketInnerProduct
      intertwiningSquareIntegrableExpansion intertwiningImaginaryUnitarity inducedInnerProductGram)
    inducedInnerProductSesquilinear leviProjectionExistence
    wavePacketIwasawaCompatibleMeasureExistence

end Langlands.Global
