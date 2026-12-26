import Langlands.Endoscopy.Classification.ComponentBridge
import Langlands.Endoscopy.Classification.ComponentCoStage
import Langlands.Endoscopy.Classification.BinaryRows
import Langlands.Endoscopy.Tempered.ComponentGeneratorRows
import Langlands.Endoscopy.CoTempered.ComponentScalarReductionProof

/-! # Co-tempered relations from the tempered rows over a local field -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Langlands.Weil.Local Tempered Tempered.InducedLabels CoTempered
open scoped Classical PadicField.CanonicalLocalField
set_option autoImplicit false
set_option maxHeartbeats 3200000
universe u v w i r o a l b m d h f j k n z y s t q
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (G : Index (Quadratic (localWeilGroup F)))

/-- The auxiliary calculations on the original local system. The scalar
and character calculations at the target have the same Aubert family. -/
structure PadicCoRows : Prop where
  pairings : StarTablePairings L.row G
  generators : GeneratorSupplements.{u,u,v,w,i,u,max (u+1) r,o,a,y,s,t,q,u,u} L.row G
  spans : L.row.OverlapSpans G
  geometric : ∃ (P : StarPlace.{u,u} (localWeilGroup F))
    (U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,u,max (u+1) r,o,l} G.degree),
    L.StageGeometry.{u,v,w,i,u,r,o,a,u,l,b,m,d} G P U ∧ (U G.extension).AssignedOutside ∧
      L.row.CoTowers.{u,v,w,i,u,max (u+1) r,o,a,l,h,f,j,k,n,z} G (U G.extension)

/-- The comparisons used before passing to a mixed parameter. -/
structure PadicCoPrinciples (row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop) : Prop where
  binary : BinaryRowsStatement.{u,v,w,i,max (u+1) r,o,a}
  steps : RowPrinciples row
  generators : GeneratorPrinciples.{u,u,v,w,i,u,max (u+1) r,o,a,y,s,t,q,u,u}
  principal : PrincipalReductionStatement.{u,v,w,i,u,max (u+1) r,o,a,u,d,l}
  ordered : OrderedAubertStatement.{u,v,w,i,u,max (u+1) r,o,a,l}

variable {F L G} {row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop}
    {C : Comparisons (localWeilGroup F)}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (rows : ∀ N, N ≤ G.degree → L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F C row N)
    (below : (L.row.componentClaims C).Below G)
    (data : L.PadicCoRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q} F G)

include rules rows in
/-- The binary comparison supplies the same row alternatives at every
index up through the given degree, including the nonsplit binary torus. -/
theorem PadicCoPrinciples.earlyRows (H : Index (Quadratic (localWeilGroup F)))
    (le : H.degree ≤ G.degree) : ComponentEarlyRows L.row C row H :=
  ((rules.binary F L.row C row).2 H.degree (rows H.degree le) H rfl).1

include rules rows below data in
/-- All conclusions used in the mixed step, with the scalar and distributional
intertwining assertions distinguished. No late comparison is used at `G`. -/
theorem PadicCoPrinciples.co :
    let A := L.row.componentClaims C
    L.PointPacketInput G ∧ A.LeviPackets G ∧ A.Hypothesis511 G ∧
      A.CoStage G ∧ A.BridgeInputs G ∧ A.CoRelations G ∧ L.PointCoStage G := by
  have early := rules.earlyRows (G := G) (L := L) (F := F) (C := C) rows
  have e := (early G le_rfl).early rules.steps
  have tests := data.generators.tests rules.generators rules.steps early below data.pairings
  obtain ⟨P,U,geo,outside,towers⟩ := data.geometric
  have co := L.coStage_of_letters G P rules.principal rules.ordered U geo outside
    below e tests data.spans data.pairings componentScalarReduction towers
  obtain ⟨h,levi,temp⟩ := (early G le_rfl).inputs rules.steps below
  have ep : ∀ K, (L.table K).TrivialEndpoint := data.generators.endpoint
  have bridge := L.row.componentBridge C G co
  exact ⟨(L.pointRanges ep G).1.mp h, levi, (L.row.componentHypothesis511_iff C G).mpr temp,
    co, bridge.1, bridge.2, (L.pointCoStage_iff C G ep).mpr co⟩

end Langlands.Endoscopy.Classification.LocalSystem
