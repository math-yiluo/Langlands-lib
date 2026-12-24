import Langlands.Endoscopy.Tempered.ActionTempered
import Langlands.Endoscopy.Tempered.ComponentInducedStage
import Langlands.Endoscopy.Tempered.IsolatedCounts

/-! # Tempered packets at a fixed standard degree -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification InducedLabels
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a

/-- The implications used to process the three sorts of local data. -/
structure RowPrinciples (row : TablePlace.{u,v,w,i,g,r,o,a} → Prop → Prop) : Prop where
  word : WordSupport row
  single : SinglePairStatement.{u,v,w,i,g,r,o,a}
  exchange : CentralExchangeStatement.{u,v,w,i,g,r,o,a}
  mark : ComponentInductionStatement.{u,v,w,i,g,r,o,max g r}
  general : GeneralStepStatement.{u,v,w,i,g,r,o,a}
  returnPacket : PacketReturnStatement.{u,v,w,i,g,r,o,a}

variable {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)
    (row : TablePlace.{u,v,w,i,g,r,o,a} → Prop → Prop) (G : Index (Quadratic W))

/-- Supply the word comparisons at one proper presentation, an action on a
proper induction, or spectral isolation with identity-parabolic data. -/
def ComponentRows (φ : G.Param) : Prop :=
  let B := L.table G.extension
  let D := L.transfer G.extension
  let R := L.ops G.extension
  let x := G.key φ
  (∃ (q : B.Presentation x) (A : Presentations R q), ComponentInductionInput R q A ∧
    ∀ z : q.Word, z.perm = 1 → ∃ τ, row (wordPlace L G φ q z τ) (C.restricted G)) ∨
  (∃ (p : B.ProperInduction x) (P : ParabolicModel (B.group x).X (p.Levi R.linear))
    (M : B.ComponentAction x p.residual p.keep (p.ind R.linear P)), ActionInput R p P M) ∨
  (∃ (Z : B.Provisional x) (E : Z.Isolation), E.Assigned ∧ (∀ π, E.total π ≤ 1) ∧
    (∀ χ π, E.counts χ π ≠ 0 → (B.group x).ComponentTempered π) ∧
    Z.Comparisons D ∧ Nonempty (Presentations R (PacketTable.Presentation.whole B x)))

/-- No later comparison at this degree is available to either clause. -/
structure ComponentEarlyRows : Prop where
  restricted : ∀ H : Index (Quadratic W), H.degree = G.degree →
    (L.componentClaims C).Below H → C.restricted H
  rows : ∀ H : Index (Quadratic W), H.degree = G.degree →
    (L.componentClaims C).Below H → C.restricted H → ∀ φ, H.Tempered φ → ComponentRows L C row H φ

variable {L C row G} {φ : G.Param}

/-- A positive-length presentation rules out the isolated alternative,
so in that case temperedness holds for the full center as well. -/
theorem ComponentRows.stage (data : ComponentRows L C row G φ) (rules : RowPrinciples row)
    (below : (L.componentClaims C).Below G) (restricted : C.restricted G) (ht : G.Tempered φ) :
    L.Relations G φ ∧ ((L.table G.extension).packet (G.key φ)).MultiplicityFree ∧
      (L.table G.extension).ComponentTemperedMembers (G.key φ) ∧
      (∀ q : (L.table G.extension).Presentation (G.key φ), 0 < q.t →
        (L.table G.extension).TemperedMembers (G.key φ)) := by
  rcases data with ⟨q,A,h,s⟩ | ⟨p,P,M,h⟩ | ⟨Z,E,ha,hf,hc,tests,⟨A⟩⟩
  · obtain ⟨rel,free,comp,temp,_⟩ := componentStageOfRows rules.word rules.single rules.exchange
      below restricted ht h s
    exact ⟨rel,free,comp,fun _ _ => temp⟩
  · obtain ⟨rel,free,comp,temp,_⟩ := componentStageOfAction rules.mark rules.general below ht h
    exact ⟨rel,free,comp,fun _ _ => temp⟩
  · have chars := tests.character (L.presents _ _) ha
    have alir := (L.ops G.extension).alir_of_whole rules.returnPacket A chars.2.2
    refine ⟨⟨chars,alir⟩,(E.free_iff ha).mpr hf,(E.component_iff ha).mpr hc,?_⟩
    intro q positive
    exact False.elim (Nat.lt_irrefl 0 (A.proper q positive))

/-- Obtain the early steps for every group at the fixed degree. -/
theorem ComponentEarlyRows.early (data : ComponentEarlyRows L C row G) (rules : RowPrinciples row) :
    L.ComponentEarly C G := by
  refine ⟨data.restricted,?_⟩
  intro H eq below restricted ψ ht
  obtain ⟨rel,free,comp,_⟩ := (data.rows H eq below restricted ψ ht).stage rules below restricted ht
  exact ⟨rel,free,comp⟩

/-- This includes all smaller parameters and only tempered ones at the
current degree, with the same table in all three conclusions. -/
theorem ComponentEarlyRows.inputs (data : ComponentEarlyRows L C row G) (rules : RowPrinciples row)
    (below : (L.componentClaims C).Below G) :
    L.PacketInput G ∧ (L.componentClaims C).LeviPackets G ∧ L.ComponentTemperedInput G :=
  L.componentBoundary C G below (data.early rules)

end Langlands.Endoscopy.Tempered
