import Langlands.Endoscopy.CoTempered.StarComponentPower
import Langlands.Endoscopy.CoTempered.StarPowerApplication

/-! # Component packet steps with an initial equation on the matched row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
open Langlands.LocalFactor.CommonClosureWeilDeligne Packet ECR InitialLanglands
universe u g r i o w t v k a l s f₁ q₁ j₂ z₁ s₂ s₃ z₄

set_option maxHeartbeats 5000000

/-- For the matched row of an actual table take the initial equation only
in the almost supercuspidal case. The first derivative and the recursive
comparisons use this same row and the same choice of parabolics. -/
def StarDirectModels {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (W : Type w) [DecidableEq W] : Prop :=
  ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    ∀ Z : StarRowLabels (L := L) (G := G) (A := A) c,
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    ∃ J : TableJacquetData (L.table G.extension) c.X.D.factors.E.field W,
      Nonempty (StarSegmentGeometry.{t,v,k,i,g,max g r,o,w,u,z₄} (F := c.X.D.factors)
        J G.degree Z.M c.blocks.basis) ∧
      ∀ H : StarPowerRow (L := L) (G := G) (A := A) c U Z, J.Actual H.T.jac →
      ∃ P : c.X.Parabolics,
        (c.X.Almost P → c.X.D.Equation) ∧
        (¬ c.X.Almost P → Nonempty (StarFirstModel c.X c.X.D.factors.E.field P H.T H.D.occ)) ∧
        JacquetRecursion.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃} L (G := G) c P H.T H.D ∧
        (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
          StarPacketMixed (L.ops G.extension) c.X)

/-- Obtain the full family of induction steps from the component tempered
input, the row and power lemmas and the models on the bounded system. -/
def StarDirectStepsStatement : Prop :=
  StarRowLemmas.{u,g,r,i,o,w,t,v,k,a,l,s} →
  StarPowerLemmas.{t,v,k,i,g,max g r,o,a,w,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.ComponentTemperedInput G → StarTablePairings L G →
    StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      StarRowModels (L := L) (G := G) U A →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    StarDirectModels.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄}
      R G F (StarBounded.family U) W →
    Nonempty (StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t}
      (R.ops G.extension) S W (starScope R G (F.domain (R.ops G.extension))))

end Langlands.Endoscopy.CoTempered
