import Langlands.Endoscopy.Generic.UnitaryPreparation
import Langlands.Endoscopy.Generic.UnitaryGermOrbitsProof
import Langlands.Endoscopy.Generic.AdjointLocal
import Langlands.Endoscopy.Generic.OrbitalModelProof
import Langlands.Endoscopy.Tempered.UnitaryNilConvergenceProof

/-! # Preparation from convergence in unitary type -/

namespace Langlands.Endoscopy.Generic
open UnitaryRegular QuasiSplitUnitary MulAction MeasureTheory HarmonicAnalysis Tempered TraceCartan
universe i v r

theorem unitaryPreparation : UnitaryPreparationStatement.{i,v,r} := by
  intro F _ _ _ _ _ a _ n G Y _ _ μ _
  let _ := LocalField.FiniteExtension.normedField F (Extension a)
  let _ := LocalField.FiniteExtension.valuativeRel F (Extension a)
  let _ := LocalField.FiniteExtension.isLocalField F (Extension a)
  let _ := unitaryAdjoint a (n+1)
  obtain ⟨hl,hs,ht,hc,hm,hr⟩ := unitaryAction F a (n+1)
  obtain ⟨hng,hd⟩ := adjointLocal (groupOf (conjugation a) (n+1))
  have hq (y : Y) (hy : IsNilpotent y.val) := (unitaryNilConvergence F a (n+1) μ y hy).1
  refine ⟨hl,hs,hng,hd,ht,hc,hm,hr μ,hq,?_⟩
  intro X R₀ hx hn hp h₀ I
  obtain ⟨O,hO,a₀,x,b,χ,D,z,hx₀,hneg,hχ,hi,hf,hdim,hR,he,hop,ha,hj,_,hq₁,hq₂,hm₁,hm₂⟩ :=
    unitaryGermOrbits F a n μ X R₀ hx hn hp h₀ hq I
  exact ⟨O,hO,a₀,x,b,χ,D,hx₀,hneg,hf,hdim,hR,
    orbitalModel μ D x z χ hχ hi he hop ha hj hq₁ hq₂ hm₁ hm₂⟩

end Langlands.Endoscopy.Generic
