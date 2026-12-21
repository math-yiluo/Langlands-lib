import Langlands.Endoscopy.Tempered.PureLocalizationStatement
import Langlands.Endoscopy.Tempered.SimultaneousTestsProof

/-! # Independence of the presentation in the component localization -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization

universe x c g v f h s a w y k r d b e j u t

/-- Restrict the component equivalence and recover both global terms on the original test. -/
theorem pureLocalization : PureLocalizationStatement.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,j,u,t} := by
  intro ι _ B A cse N F D hD C T α hα test hp
  let β : Signs.X A cse ≃ T := α.subtypeEquiv hα
  have terms : ∀ i (z : D.Test),
      D.comparison.operatorTerm i z = C.op (β i) (test z) ∧
      D.comparison.endoscopicTerm i z = C.endo (β i) (test z) := by
    intro i z
    obtain ⟨z', hsrc, hop, hen⟩ := hp z i
    obtain ⟨op_eq, endo_eq⟩ := (D.compatible hD).2 z z' hsrc i
    exact ⟨op_eq.trans ((D.products.1 i z'.src z'.extra).trans hop.symm),
      endo_eq.trans ((D.products.2 i (z'.tgt i) z'.extra).trans hen.symm)⟩
  exact ⟨⟨β, test, fun i z => (terms i z).1, fun i z => (terms i z).2⟩,
    fun _ => rfl, fun _ => rfl⟩

end Langlands.Endoscopy.Tempered
