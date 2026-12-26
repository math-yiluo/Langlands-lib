import Langlands.Endoscopy.Generic.EvenPreparation
import Langlands.Endoscopy.Generic.EvenGermOrbitsProof
import Langlands.Endoscopy.Generic.AdjointLocal
import Langlands.Endoscopy.Generic.OrbitalModelProof
import Langlands.Endoscopy.Tempered.EvenNilConvergenceProof

/-! # Preparation from convergence in even orthogonal type -/

namespace Langlands.Endoscopy.Generic
open EvenOrthogonal MulAction MeasureTheory HarmonicAnalysis Tempered
universe i v r w

theorem evenPreparation : EvenPreparationStatement.{i,v,r,w} := by
  intro p _ K T F m d G Y _ _ μ _
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ := evenAdjoint m d
  obtain ⟨hl,hs,ht,hc,hm,hr⟩ := evenAction F m d
  obtain ⟨hng,hd⟩ := adjointLocal (evenPoints m d)
  have hq (y : Y) (hy : IsNilpotent y.val) := (evenNilConvergence T m d μ y hy).1
  refine ⟨hl,hs,hng,hd,ht,hc,hm,hr μ,hq,?_⟩
  intro X R₀ hx hn hp h₀ I
  obtain ⟨O,hO,a₀,x,b,χ,D,z,hx₀,hneg,hχ,hi,hf,hdim,hR,he,hop,ha,hj,_,hq₁,hq₂,hm₁,hm₂⟩ :=
    evenGermOrbits F m d μ X R₀ hx hn hp h₀ hq I
  exact ⟨O,hO,a₀,x,b,χ,D,hx₀,hneg,hf,hdim,hR,
    orbitalModel μ D x z χ hχ hi he hop ha hj hq₁ hq₂ hm₁ hm₂⟩

end Langlands.Endoscopy.Generic
