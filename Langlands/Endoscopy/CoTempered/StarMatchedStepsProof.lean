import Langlands.Endoscopy.CoTempered.StarMatchedSteps

/-! # Proof of the scalar induction steps from matched rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q f₁ q₁ j₂ z₁ s₁ s₂ s₃

set_option maxHeartbeats 4000000 in
theorem starMatchedSteps :
    StarMatchedStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q,f₁,q₁,j₂,z₁,s₁,s₂,s₃} := by
  intro lem V _ _ L G hp ht pair spec Λ S A U rows W _ names R F models
  have packet : R.PacketInput G := (lem.restrict L G G.degree le_rfl).1 hp
  apply lem.chosen lem.initial lem.shape lem.direct lem.rules lem.steps R G packet F W names
  intro c onto
  obtain ⟨Z,matchRow⟩ := lem.matched lem.rows lem.rules.criterion L G ht pair spec A U rows names c onto
  let _ := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  obtain ⟨Y,branch⟩ := models c onto Z
  obtain ⟨H⟩ := matchRow Y
  obtain ⟨P,init,recurs⟩ := branch H
  refine ⟨⟨P,H.T,H.previous,H.D,?_⟩⟩
  apply lem.recursive lem.models lem.shape lem.direct lem.rules.criterion R G c P H.T H.D H.previous recurs
  intro ha
  obtain ⟨N,I,compare⟩ := init ha
  refine lem.initialBranch c P H.T H.D Z.Z H.perm N I (R.presents _)
    H.previous Z.catalog H.action ?_ ?_ (fun _ => compare) ha
  · intro x temp coord
    unfold InitialTemperedLabels
    rw [H.labels]
    exact Z.tempered x temp coord
  · intro good
    obtain ⟨ambient,_⟩ := H.ambient good
    exact ⟨ambient⟩

end Langlands.Endoscopy.CoTempered
