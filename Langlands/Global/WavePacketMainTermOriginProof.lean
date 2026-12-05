import Langlands.Global.LocalWavePacketMainTermOriginReduction
import Langlands.Global.LocalWavePacketMainTermFamilyProof

/-!
# The value at the origin of the `(G, M)`-family of Lapid's main terms

This module proves `WavePacketMainTermOriginStatement` (Lapid 2011, §8, p.328, after Arthur 1982,
§§1–2) without hypotheses. The reduction `wavePacketMainTermOriginReduction` derives it from
`IntertwiningSquareIntegrableExpansionStatement`, the finite meromorphic expansion of `M(w, λ)φ`
in square-integrable automorphic forms, and
`MainTermFamily.intertwiningSquareIntegrableExpansion` proves that premise.
-/

namespace Langlands.Global

/-- **Lapid 2011, §8, p.328: the value at the origin of the `(G, M)`-family of the main terms.**
On the imaginary axis, `(φ(λ), M(w⁻¹, wλ)φ'(wλ))_P = (M(w, λ)φ(λ), φ'(wλ))_{P'}` for the finite
expansions supplied in the hypotheses of `WavePacketMainTermOriginStatement`. -/
theorem wavePacketMainTermOrigin : WavePacketMainTermOriginStatement :=
  wavePacketMainTermOriginReduction MainTermFamily.intertwiningSquareIntegrableExpansion

end Langlands.Global
