import Langlands.Endoscopy.CoTempered.StarRecursiveModels

/-! # Proof of the recursive model comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter JacquetBlocks
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q f₁ q₁ j₂ z₁ s₁ s₂ s₃

set_option maxHeartbeats 2500000 in
/-- The initial rows, the first derivative model, the models of cases (a) and (b) at the
actual shorter occurrences and the mixed lift of case (c) give `StarBranchInputs` at the
same swap. -/
theorem starRecursiveModels :
    StarRecursiveModelsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q,f₁,q₁,j₂,z₁,s₁,s₂,s₃} := by
  intro A shape direct criterion V _ _ L G Λ S W _ ok c P T D prev H init
  refine ⟨init,?_,?_,?_,H.mixed⟩
  · intro hn
    let _ := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    obtain ⟨M⟩ := H.first hn
    exact ⟨FirstWitnessRealization.ofSpectrum T.spectrum D.occ M.F M.rep D.param M.attached M.twist
      M.aubert M.casselman M.parity M.support (fun ρ d hd hm _ => T.top _ ρ d hd hm) M.detects⟩
  · exact JacquetModelA.even.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₁,s₂}
      (V := V) (K := G.extension) (B := L.table G.extension)
      (J := L.transfer G.extension) (R := L.ops G.extension) (S := S) (W := W) (ok := ok)
      A.select A.trace A.good A.marks A.word A.insert direct A.ordinary
      A.matchWeil A.sum shape A.projection criterion A.ambient c P T D H.even
  · exact JacquetModelB.odd.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₁,s₂,s₃}
      (V := V) (K := G.extension) (B := L.table G.extension)
      (J := L.transfer G.extension) (R := L.ops G.extension) (S := S) (W := W) (ok := ok)
      A.select A.trace A.good A.marks A.word A.insert A.matchWeil direct
      A.ordinary shape c P T D prev H.odd

end Langlands.Endoscopy.CoTempered
