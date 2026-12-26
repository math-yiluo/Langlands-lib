import Langlands.Endoscopy.Generic.EvenGermOrbits
import Langlands.Endoscopy.Generic.RegularGerm
import Langlands.Endoscopy.Generic.EvenActionProof
import Langlands.Endoscopy.Generic.EvenOrbitOpenProof
import Langlands.Endoscopy.Generic.EvenRepresentativesProof

/-! # Assembling the even orthogonal nilpotent fiber -/

namespace Langlands.Endoscopy.Generic
open EvenOrthogonal MulAction MeasureTheory HarmonicAnalysis Tempered
universe i v

theorem evenGermOrbits : EvenGermOrbitsStatement.{i,v} := by
  intro F _ _ _ _ _ m d G Y
  let _ := evenAdjoint m d
  intro _ _ _ μ _ X R₀ hx hn hp h₀ hq I
  let _ : SecondCountableTopology G := (evenAction F m d).2.1
  obtain ⟨O,hO,a₀,x,he,hx',hu⟩ := evenRepresentatives F m d X hx hn hp
  obtain ⟨b,χ,hc,hi,hf,hop⟩ := evenOrbitOpen F m d
  let dim := fun y : Y => Module.finrank F (LinearMap.range
    ((LinearMap.mulLeft F y.val - LinearMap.mulRight F y.val).comp (lieSpace m d).subtype))
  obtain ⟨D,z,horb⟩ := regularGerm F μ x a₀ R₀ χ {y : Y | IsNilpotent y.val}
    (fun y => y.val ^ (2*m) ≠ 0) (2*m*(m+1)) dim hi hf (evenNilFinite F m d)
    (fun a => ⟨(hx' a).1,(hx' a).2.1⟩) hu hop
    (fun y hy => (evenRegularRank F m d y hy).2.mpr)
    (fun y _ h => evenLowerRank F m d y (not_not.mp h))
    (fun y hy => (evenOrbit F m d y).2 hy) hq (he.symm ▸ h₀) I
  exact ⟨O,hO,a₀,x,b,χ,D,z,he,hx',hc,hi,hf,horb⟩

end Langlands.Endoscopy.Generic
