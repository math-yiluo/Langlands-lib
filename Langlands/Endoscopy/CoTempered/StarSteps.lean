import Langlands.Endoscopy.CoTempered.StarPacketB
import Langlands.Endoscopy.CoTempered.StarPacketC
import Langlands.Endoscopy.CoTempered.StarSwap

/-! # The four branches of scalar induction on a common packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind JacquetBlocks
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z

variable {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S}

/-- Data at the chosen tempered occurrence. The two derivative lifts are
required only for the corresponding residual parameters. -/
structure StarStepLifts
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok)
    (P : c.X.Parabolics) (T : JacquetTable (L.table G.extension) W)
    (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L) : Prop where
  initial : c.X.Almost P → c.X.D.Equation
  first : ¬ c.X.Almost P →
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    Nonempty (FirstWitnessRealization c.X c.X.D.factors.E.field P T.system D.occ)
  even : ¬ c.X.Almost P → ∀ (C : StarChain c.X.φ₀ c.X.p₀), C.CaseA →
    ∀ τ, T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ →
      TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
      Nonempty (JacquetLiftA.{u,g,max g r,i,o,w,t,v,k,a,l,s,o} c C T D τ)
  odd : ¬ c.X.Almost P → ∀ (C : StarChain c.X.φ₀ c.X.p₀), C.CaseB →
    ∀ τ, T.spectrum.prev C.ρ C.d D.occ = some τ →
      TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m →
      Nonempty (StarLiftB.{u,g,max g r,i,o,w,t,v,k,a,l,s,o} c C T D τ)
  mixed : ¬ c.X.Almost P → ∀ (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC →
    Nonempty (StarLiftC.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,z} L c C)

/-- The row is determined by the residual packet and the assigned Aubert
family. The same duality, model and occurrence enter all Jacquet comparisons. -/
structure StarStepRow
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok) where
  P : c.X.Parabolics
  T : JacquetTable (L.table G.extension) W
  previous : T.Previous
  bound : c.key.G = G ∨ c.key.G.degree < G.degree
  co : c.pres.residual.G.CoTempered c.pres.residual.ψ
  independent : LinearIndependent ℂ (fun b : (L.table G.extension).C.Block => fun y =>
    Matrix.trace (((L.table G.extension).block c.pres.residual.G c.pres.residual.field_eq b).val y).val)
  exchange : ∀ h, StarExchange c.blocks T.L (U.source c.pres.residual h co).swap
  basis : W ↪ U.R.Class
  fixed : ∀ j, U.R.dual (basis (c.blocks.label j)) = basis (c.blocks.label j)
  middle : ∀ h j, ¬Even ((L.table G.extension).C.arthurDim
      (((L.table G.extension).P c.pres.residual).block j)) →
    ((U.source c.pres.residual h co).weights j).middle = {basis (c.blocks.label j)}
  lifts : ∀ h (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L),
    D.I = U.R → HEq D.row (U.source c.pres.residual h co) → D.dual = U.J →
    D.occ.key = (U.source c.pres.residual h co).swap.original →
    (L.table G.extension).Y.group D.occ.code.1 = c.X.D.inducing.group →
    HEq (((L.table G.extension).Y.group D.occ.code.1).model (U.J.dual _ D.occ.code.2)) c.X.D.π₀ →
    StarStepLifts.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z} L (G := G) c P T D

universe d q h

/-- The derivative implications used for a spectrum with a fixed set of
representation and expansion universes. -/
structure StarJacquetRules : Prop where
  criterion : JacquetCriterionStatement.{w,d,q,i,o,h}
  ascend : JacquetAscentStatement.{w,d}
  odd : JacquetOddRuleStatement.{w,d,q,i,o,h}

/-- Component implications for the four branches. -/
structure StarStepLemmas : Prop where
  swap : StarSwapStatement.{u,g,max g r,i,o,w,t,v,k,s}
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
  caseC : StarCaseCLemmas.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,z}
  packetC : StarPacketCStatement.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,z}

/-- Pass from the local comparison data for the actual marked cases to the
hypotheses of scalar induction in AGIKMS §§7.2–7.6. -/
def StarStepsStatement : Prop :=
  StarJacquetRules.{i,o,w,max o t,max ((max g r)+1) v,(max g r)+1} →
  StarStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
    U.Assigned → L.PacketInput G → ∀ {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ)
    (W : Type w) [DecidableEq W]
    (ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S),
    (∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok,
      Nonempty (StarStepRow.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z} L (G := G) U c)) →
    Nonempty (StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t} (L.ops G.extension) S W ok)

end Langlands.Endoscopy.CoTempered
