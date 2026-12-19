import Langlands.Endoscopy.Generic.Induction
import Langlands.Endoscopy.Generic.ComponentProof
import Langlands.Endoscopy.Generic.RegularTestProof

/-! # From the regular comparisons to the strong packet conjecture -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Whittaker Tempered

universe g i s v e h j t z d o p k l

/-- The nonarchimedean inference of D.1.2: equation (†) at a proper semisimple
lift of every nonidentity component, followed by the finite component group
inference. -/
theorem genericInduction : InductionStatement.{g,i,s,v,e,h,j,t,z,d,o,p,k,l} := by
  intro F _ _ _ _ _ G _ _ _ _ _ _ _ _ μ _ w P S _ _ C Q realized
    lifts exists_factor tests large ecr lower
  apply component Q.pairing.ρ Q.pairing.distinct large
    (fun a => Nontrivial (functionals w.U w.χ (Q.π a)))
  intro a ha
  obtain ⟨x, hx, hs⟩ := lifts a ha
  -- A lift whose connected centralizer is the whole dual group has trivial class.
  have proper : P.Proper x := by
    intro he
    apply ha
    rw [← hx, C.kernel]
    refine ⟨1, mem_connectedComponent, ?_⟩
    rw [Subgroup.coe_one, inv_one, mul_one, Subgroup.mem_centralizer_iff]
    intro y hy
    have hmem : y ∈ P.endoscopicDual x := he.symm ▸ hy
    exact (connectedComponentIn_subset _ _ hmem).2
  obtain ⟨D, hD⟩ := exists_factor x proper hs
  obtain ⟨A⟩ := tests x proper D hD
  rw [← hx]
  exact regularTest μ D.ν Q.characters D.packet.characters D.matching w.U w.χ
    (fun r => (A.datum r).U) (fun r => (A.datum r).χ) A.test
    (fun r => (D.labels (A.datum r)).value)
    (fun b => Q.pairing.value b (C.proj x)) D.stable
    (fun r => D.degree (A.datum r))
    (fun r => lower x proper D hD (A.datum r)) (ecr x proper D hD)

end Langlands.Endoscopy.Generic
