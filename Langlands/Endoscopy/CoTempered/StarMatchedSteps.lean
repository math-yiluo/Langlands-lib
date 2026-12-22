import Langlands.Endoscopy.CoTempered.StarMatchedRow
import Langlands.Endoscopy.CoTempered.StarRecursiveModels
import Langlands.Endoscopy.CoTempered.StarChosenSteps
import Langlands.Endoscopy.CoTempered.StarBoundedInputs

/-! # The scalar induction steps from matched Jacquet rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q f₁ q₁ j₂ z₁ s₁ s₂ s₃

/-- Implications for the chosen labels, the Jacquet comparisons and the
four clauses of scalar induction. -/
structure StarMatchedLemmas : Prop where
  restrict : StarBoundedInputsStatement.{t,v,k,i,g,max g r,o,a}
  rows : StarRowLemmas.{u,g,r,i,o,w,t,v,k,a,l,s}
  matched : StarMatchedRowStatement.{u,g,r,i,o,w,t,v,k,a,l,s}
  initialBranch : StarInitialBranchStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,q}
  models : StarModelLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁}
  recursive : StarRecursiveModelsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q,f₁,q₁,j₂,z₁,s₁,s₂,s₃}
  initial : StarPacketInitialStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,q}
  shape : StarShapeStatement.{u,g,max g r,i,o,w,t,v,k}
  direct : DirectSumLStatement.{u}
  rules : StarJacquetRules.{i,o,w,max o t,max ((max g r)+1) v,(max g r)+1}
  steps : StarStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z}
  chosen : StarChosenStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q}

set_option maxHeartbeats 3000000 in
/-- Choose the Jacquet operators after the Weil labels. Once the inducing
and ambient rows are matched, take the parabolics and the appropriate
comparison on that row. -/
def StarBranchModels {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (W : Type w) [DecidableEq W] : Prop :=
  ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    ∀ Z : StarRowLabels (L := L) (G := G) (A := A) c,
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    ∃ Y : StarTableData (L.table G.extension) c.X.D.factors.E.field Z.M,
      ∀ H : StarMatchedRow (L := L) (G := G) (A := A) c U Z Y,
      ∃ P : c.X.Parabolics,
        (c.X.Almost P →
          ∃ (N : W → ℕ → Module.End ℕ (TableIrr (L.table G.extension) →₀ ℕ))
            (I : W → Module.End ℕ (TableIrr (L.table G.extension) →₀ ℕ)),
            Nonempty (InitialBranchComparison c P H.T H.D Z.Z H.perm N I)) ∧
        StarRecursiveModels.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,f₁,q₁,j₂,z₁,s₁,s₂,s₃}
          L (G := G) c P H.T H.D

set_option maxHeartbeats 3000000 in
/-- On the bounded system the matched operators and the model comparisons
provide all the steps of the packet induction with one set of parabolics. -/
def StarMatchedStepsStatement : Prop :=
  StarMatchedLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q,f₁,q₁,j₂,z₁,s₁,s₂,s₃} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.TemperedInput G → StarTablePairings L G →
    StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      StarRowModels (L := L) (G := G) U A →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    StarBranchModels.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,f₁,q₁,j₂,z₁,s₁,s₂,s₃}
      R G F (StarBounded.family U) W →
    Nonempty (StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t}
      (R.ops G.extension) S W (starScope R G (F.domain (R.ops G.extension))))

end Langlands.Endoscopy.CoTempered
