import Langlands.Endoscopy.Rigid.Global.GlobalVanishingLevel
import Langlands.Endoscopy.Rigid.Global.GlobalVanishingStatement
import Langlands.Endoscopy.Rigid.Global.LocalVanishingProof

/-! # Global vanishing of continuous `H¹` for the global rigid band

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*,
Proposition 3.4.6: for every number field `F`, every choice of embeddings `ι` and every
admissible tower, a continuous crossed homomorphism from the absolute Galois group of `F` to the
global geometric points of the band is principal, with a single witness in the inverse limit.

The proof combines local vanishing at the finite places (`localVanishingStatement`, Kaletha
Proposition 3.4.5) with `globalBandH1Vanishes_of_localBandH1Vanishes`.
-/

namespace Langlands.Endoscopy.Rigid.Global

universe u

/-- Kaletha, Proposition 3.4.6: vanishing of continuous `H¹` of the absolute Galois group with
values in the global geometric points of the band. -/
theorem globalVanishingStatement : GlobalVanishingStatement.{u} :=
  fun F _ _ ι T hT => globalBandH1Vanishes_of_localBandH1Vanishes fun v =>
    localVanishingStatement F ι T hT (.inr v)

end Langlands.Endoscopy.Rigid.Global
