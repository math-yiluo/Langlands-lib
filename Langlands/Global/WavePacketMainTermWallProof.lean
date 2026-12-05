import Langlands.Global.LocalWavePacketMainTermWallStatement
import Langlands.Global.LocalWavePacketMainTermWallReduction
import Langlands.Global.LocalWavePacketMainTermFamilyProof
import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.AdelicStandardIntertwiningWallShiftProof

/-! # Proof of the wall relation of Lapid's main-term inner products

Lapid 2011, §8, p.328, after Arthur 1982, §§1–2, pp.1298–1299: the inner products
`F^{e,β}_{S,t,t'}(λ, λ')` of the main term agree along a wall.

* `wavePacketMainTermWall`: `WavePacketMainTermWallStatement`, with no hypotheses. It is
  `wavePacketMainTermWallReduction` applied to the Library proofs of its four inputs:
  the finite expansions of intertwining operators on square-integrable forms
  (`MainTermFamily.intertwiningSquareIntegrableExpansion`), the cocycle relation
  (`intertwiningCocycle`), unitarity on the imaginary axis
  (`MainTermFamily.intertwiningImaginaryUnitarity`) and the wall shift
  (`standardIntertwiningWallShift`). -/

namespace Langlands.Global

/-- **The wall relation of the main-term inner products** (Lapid 2011, §8, p.328, after
Arthur 1982, §§1–2, pp.1298–1299). For `s ∈ Ω(S, S₂)` fixing the wall `⟨μ, α^∨⟩ = 0` of
`𝔞_S^*`, representatives `t₂ = s t`, `t₂' = s t'` and imaginary `λ`, `λ'` with
`⟨tλ + t'λ̄', α^∨⟩ = 0`, the inner products `F^{e,β}_{S,t,t'}(λ, λ')` and
`F^{s e,β}_{S₂,t₂,t₂'}(λ, λ')` are equal. The proof applies `wavePacketMainTermWallReduction`
to `MainTermFamily.intertwiningSquareIntegrableExpansion`, `intertwiningCocycle` (in universe
`0`), `MainTermFamily.intertwiningImaginaryUnitarity` and `standardIntertwiningWallShift`. -/
theorem wavePacketMainTermWall : WavePacketMainTermWallStatement :=
  wavePacketMainTermWallReduction MainTermFamily.intertwiningSquareIntegrableExpansion
    intertwiningCocycle MainTermFamily.intertwiningImaginaryUnitarity
    standardIntertwiningWallShift

end Langlands.Global
