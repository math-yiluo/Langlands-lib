import Langlands.BushnellKutzko.MaximalOrderBetaExtensionStatement
import Langlands.BushnellKutzko.MaximalOrderBetaExtension.Assembly
import Langlands.BushnellKutzko.MaximalOrderBetaExtension.CoprimeIndex
import Langlands.BushnellKutzko.MaximalOrderLineDoubling

namespace Langlands.BushnellKutzko

universe uF uV uW

/-- **BK93 (5.2.2)(i) in the case of a maximal order.** Let `ψ_F` be an additive character of
`F` with the conductor convention of BK93 (`IsBKAdditiveCharacter`), and let `[𝔄, n, 0, β]` be a
simple stratum for which `𝔅 = 𝔄 ∩ End_{F[β]}(V)` is a maximal hereditary order. For every choice
`q` of a defining sequence, every representation `η` of `J¹(β, 𝔄)` over a simple character
`θ ∈ C(𝔄, 0, β)` for `ψ_F` (the groups and characters formed with `q.tail`) has a
`β`-extension. -/
theorem maximalOrderBetaExtension : MaximalOrderBetaExtensionStatement.{uF, uV, uW} := by
  intro F _ _ _ _ V _ _ ψ hψ S hr hs hper q θ hθ W _ _ η hη
  obtain ⟨R, ε, hε, t, hL⟩ := S.exists_isLineDecomposition hs.1 hper
  exact MaximalOrderBetaExtension.exists_betaExtension_of_lineData hψ S hr hs q hθ η hη
    (hL.lineData_of_coprime hr hs q hψ hθ (hL.coprime_relIndex hr hs q))

end Langlands.BushnellKutzko
