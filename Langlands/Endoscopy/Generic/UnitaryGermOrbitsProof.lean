import Langlands.Endoscopy.Generic.UnitaryGermOrbits
import Langlands.Endoscopy.Generic.RegularGerm
import Langlands.Endoscopy.Generic.UnitaryActionProof
import Langlands.Endoscopy.Generic.UnitaryOrbitOpenProof
import Langlands.Endoscopy.Generic.UnitaryRepresentativesProof

/-! # Assembling the unitary nilpotent fiber -/

namespace Langlands.Endoscopy.Generic
open UnitaryRegular QuasiSplitUnitary MulAction MeasureTheory HarmonicAnalysis Tempered TraceCartan
universe i

theorem unitaryGermOrbits : UnitaryGermOrbitsStatement.{i} := by
  intro F _ _ _ _ _ a _ n G Y
  let _ := LocalField.FiniteExtension.normedField F (Extension a)
  let _ := unitaryAdjoint a (n+1)
  intro _ _ _ μ _ X R₀ hx hn hp h₀ hq I
  let _ : SecondCountableTopology G := (unitaryAction F a (n+1)).2.1
  obtain ⟨O,hO,a₀,x,he,hx',hu⟩ := unitaryRepresentatives F a n X hx hn hp
  obtain ⟨b,χ,hc,hi,hf,hop⟩ := unitaryOrbitOpen F a n
  let dim := fun y : Y => Module.finrank F (LinearMap.range
    ((LinearMap.mulLeft F y.val - LinearMap.mulRight F y.val).comp (lieSpace a (n+1)).subtype))
  obtain ⟨D,z,horb⟩ := regularGerm F μ x a₀ R₀ χ {y : Y | IsNilpotent y.val}
    (fun y => y.val ^ n ≠ 0) ((n+1)*n) dim hi hf (unitaryNilFinite F a (n+1))
    (fun j => ⟨(hx' j).1,(hx' j).2.1⟩) hu hop
    (fun y hy => (unitaryRegularRank F a (n+1) y (Nat.succ_pos n) hy).mpr)
    (fun y _ h => unitaryLowerRank F a (n+1) y (Nat.succ_pos n) (not_not.mp h))
    (fun y hy => (unitaryOrbit F a (n+1) y).2 hy) hq (he.symm ▸ h₀) I
  exact ⟨O,hO,a₀,x,b,χ,D,z,he,hx',hc,hi,hf,horb⟩

end Langlands.Endoscopy.Generic
