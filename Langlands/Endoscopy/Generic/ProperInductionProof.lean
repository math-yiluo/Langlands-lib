import Langlands.Endoscopy.Generic.ProperInduction
import Langlands.Endoscopy.Generic.GermTestProof
import Langlands.Endoscopy.Generic.InductionProof
import Langlands.Endoscopy.Generic.SemisimpleProof
import Langlands.Endoscopy.Generic.FactorizationProof

/-! # The generic packet conclusion over proper factorizations -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered

universe g i s v e h j t z d o p k l r b

/-- The finite-place implication of D.1.2: `genericInduction` with semisimple lifts,
realizations of proper factorizations and regular tests from the two germs. -/
theorem properInduction : ProperInductionStatement.{g,i,s,v,e,h,j,t,z,d,o,p,k,l,r,b} := by
  intro F _ _ _ _ _ G _ _ _ _ _ _ _ _ _ μ _ _ _ w P S _ _ C Q A algebraic germs large ecr lower
  refine genericInduction.{g,i,s,v,e,h,j,t,z,d,o,p,k,l} μ w C Q A.packets
    (fun a _ => semisimple P C algebraic a) ?_ ?_ large ecr lower
  · intro x hp hs
    obtain ⟨E, _⟩ := factorization P x hs
    obtain ⟨D, hD, _⟩ := A.covers x hp E
    exact ⟨D, hD⟩
  · intro x hp D hD
    obtain ⟨T⟩ := germs x hp D hD
    let := T.regular
    let := T.right
    let := T.finiteO
    let := T.finite
    obtain ⟨f, f', h⟩ := germTest.{g,h,i,j,v,z,o,p,k,l,r,b} T.ψ μ D.ν Q.characters
      D.packet.characters D.matching w.U w.χ (fun a => (T.datum a).U)
      (fun a => (T.datum a).χ) T.test
    exact ⟨⟨T.R, T.datum, T.test.test f f' h, RingEquiv.refl F, continuous_id, continuous_id⟩⟩

end Langlands.Endoscopy.Generic
