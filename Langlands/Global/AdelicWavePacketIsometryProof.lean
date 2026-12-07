import Langlands.Global.AdelicWavePacketIsometryReduction
import Langlands.Global.AdelicInducedInnerProductIntegrableProof
import Langlands.Global.AdelicLocalWavePacketStatement
import Langlands.Global.AdelicLocalWavePacketProof

/-! # Proof of `WavePacketIsometryStatement`

The wave packet isometry (Lapid 2011, Theorem 2; Arthur 2005, Theorem 7.2(b)). The work is
done in `Langlands.Global.AdelicWavePacketIsometryReduction`, which derives the isometry from
Lapid's Proposition 2 and the absolute convergence of the inner products `(·,·)_P` on
`A^2_P`; this module applies that reduction to the proofs of the two inputs. Proposition 2
(`WavePacketInnerProductStatement`) is obtained from its form for smooth wave packets
(`localWavePacketInnerProduct`) by `wavePacketInnerProduct_of_local`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global

/-- The wave packet isometry (Lapid 2011, Theorem 2; Arthur 2005, Theorem 7.2(b)): the
symmetrized sum `Φ = ∑ i, (n_P i)⁻¹ Θ i` of wave packets of a finite Weyl-compatible family is
square integrable on `G(F) \ G(𝔸)`, with `‖Φ‖² = ∑ i, (n_P i)⁻¹ ∫ ‖F i‖²_{P i}`. -/
theorem wavePacketIsometry : WavePacketIsometryStatement :=
  wavePacketIsometry_of_innerProduct (wavePacketInnerProduct_of_local localWavePacketInnerProduct)
    inducedInnerProductIntegrable

end Langlands.Global
