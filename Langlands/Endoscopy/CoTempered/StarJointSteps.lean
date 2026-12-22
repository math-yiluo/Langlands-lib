import Langlands.Endoscopy.CoTempered.StarMatchedSteps
import Langlands.Endoscopy.CoTempered.JacquetRecursion

/-! # Jacquet induction with a mixed comparison on a smaller packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s q f₁ q₁ j₂ z₁ s₂ s₃

set_option maxHeartbeats 3000000

-- The dimensions of a Jacquet spectrum depend on these maxima.
set_option linter.checkUnivs false in
/-- The initial and Jacquet implications for a matched row. The three zeta
identities enter case (a) even when the mixed comparison is supplied separately. -/
structure StarJointLemmas : Prop where
  rows : StarRowLemmas.{u,g,r,i,o,w,t,v,k,a,l,s}
  matched : StarMatchedRowStatement.{u,g,r,i,o,w,t,v,k,a,l,s}
  initialBranch : StarInitialBranchStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,q}
  models : StarModelLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁}
  initial : StarPacketInitialStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,q}
  shape : StarShapeStatement.{u,g,max g r,i,o,w,t,v,k}
  direct : DirectSumLStatement.{u}
  rules : StarJacquetRules.{i,o,w,max o t,max ((max g r)+1) v,(max g r)+1}
  stepA : JacquetStepAStatement.{u,g,max g r,i,o,w,max o t,o}
  expansion : JacquetExpansionStatement.{u,g,max g r,i,o,w}
  tensor : InitialTensorStatement.{u,u,w}
  spectrum : WeilSpectrumStatement.{u,u}
  block : JacquetBlockStatement
  segment : SegmentZetaStatement
  packetA : JacquetPacketAStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,o}
  stepB : JacquetCaseBStatement.{u,g,max g r,i,o,w,max o t,o}
  sum : SumGammaStatement.{u,u}
  packetB : StarPacketBStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,o}
  initialZeta : InitialZetaStatement
  raw : RawZetaStatement
  zeta : JacquetZetaStatement.{w}
  inductionRules : JacquetInduction.Rules.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁}
  cancel : SimConjCancelStatement.{u,0}
  lambda : BlockLambdaStatement.{u}

/-- One choice of parabolics serves all four cases. For case (c) it suffices
that the replacement is an actual packet occurrence satisfying the smaller
comparison, irrespective of how the morphism of induced representations is obtained. -/
def StarJointModels {V : Type t} [Group V] [TopologicalSpace V]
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
        (¬ c.X.Almost P → Nonempty (StarFirstModel c.X c.X.D.factors.E.field P H.T H.D.occ)) ∧
        JacquetRecursion.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃} L (G := G) c P H.T H.D ∧
        (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
          StarPacketMixed (L.ops G.extension) c.X)

/-- Construct the packet induction steps on the restriction to the ambient degree. -/
def StarJointStepsStatement : Prop :=
  StarJointLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.TemperedInput G → StarTablePairings L G →
    StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      StarRowModels (L := L) (G := G) U A →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    StarJointModels.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃}
      R G F (StarBounded.family U) W →
    Nonempty (StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t}
      (R.ops G.extension) S W (starScope R G (F.domain (R.ops G.extension))))

end Langlands.Endoscopy.CoTempered
