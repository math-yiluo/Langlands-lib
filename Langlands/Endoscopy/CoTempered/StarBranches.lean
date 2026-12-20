import Langlands.Endoscopy.CoTempered.StarSteps
import Langlands.Endoscopy.CoTempered.StarPacketInitial
import Langlands.Endoscopy.CoTempered.PacketCharts
import Langlands.Endoscopy.CoTempered.SwapGeometry

/-! # Jacquet inputs for scalar induction on the co-tempered rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind JacquetBlocks
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
open PacketCoordinates
universe u g r i o w t v k a l s n f j₁ b e j m z q

variable {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S}

/-- Inputs at the actual tempered occurrence. In the almost supercuspidal case
only the comparison of the same type needs the ambient Jacquet row. -/
structure StarBranchInputs
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok)
    (P : c.X.Parabolics) (T : JacquetTable (L.table G.extension) W)
    (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L) : Prop where
  initial : c.X.Almost P →
    ∃ H : InitialTableInputs.{u,g,max g r,i,o,w,t,v,k,a,l,s,q} c P T D,
      Nonempty (InitialOrdinaryRow c P T D H) ∧
      ((L.table G.extension).C.goodType ((L.table G.extension).P c.key).group (c.pres.gl c.T.j) →
        Nonempty (InitialSameTable c P T D H))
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

/-- The common Jacquet table, its labels and the comparisons with the assigned
row at the inducing key. -/
structure StarRowInputs
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok)
    (h : c.pres.residual.G.degree ≤ G.degree) (co : c.pres.residual.G.CoTempered c.pres.residual.ψ)
    where
  P : c.X.Parabolics
  T : JacquetTable (L.table G.extension) W
  previous : T.Previous
  exchange : StarExchange c.blocks T.L (U.source c.pres.residual h co).swap
  basis : W ↪ U.R.Class
  fixed : ∀ j, U.R.dual (basis (c.blocks.label j)) = basis (c.blocks.label j)
  middle : ∀ j, ¬Even ((L.table G.extension).C.arthurDim
      (((L.table G.extension).P c.pres.residual).block j)) →
    ((U.source c.pres.residual h co).weights j).middle = {basis (c.blocks.label j)}
  lifts : ∀ (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L),
    D.I = U.R → HEq D.row (U.source c.pres.residual h co) → D.dual = U.J →
    D.occ.key = (U.source c.pres.residual h co).swap.original →
    (L.table G.extension).Y.group D.occ.code.1 = c.X.D.inducing.group →
    HEq (((L.table G.extension).Y.group D.occ.code.1).model (U.J.dual _ D.occ.code.2)) c.X.D.π₀ →
    StarBranchInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q} L (G := G) c P T D

/-- Keep the specified domain of local models and require every ambient key
used in the recursion to be co-tempered and in the induction range. -/
def starScope (G : Index (Quadratic V))
    (dom : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S) :
    StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S :=
  fun {x} {_ _ _ _ _} H => InRange G x ∧ dom H

/-- Derive all four scalar induction rules from block comparisons, the initial
Jacquet rows and the lifts of the specified derivatives. -/
def StarBranchesStatement : Prop :=
  StarStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z} →
  StarPacketInitialStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,q} →
  StarShapeStatement.{u,g,max g r,i,o,w,t,v,k} → DirectSumLStatement.{u} →
  StarJacquetRules.{i,o,w,max o t,max ((max g r)+1) v,(max g r)+1} →
  StarStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
    U.Assigned → L.PacketInput G → ∀ {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ)
    (W : Type w) [DecidableEq W]
    (dom : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S),
    (∀ x : Key G.extension, LinearIndependent ℂ (fun b : (L.table G.extension).C.Block =>
      fun z => Matrix.trace (((L.table G.extension).block x.G x.field_eq b).val z).val)) →
    (∀ x : Key G.extension, InRange G x → ∀ p : (L.table G.extension).Presentation x,
      p.residual.G.CoTempered p.residual.ψ) →
    (∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W (starScope L G dom),
      ∀ h co, Nonempty (StarRowInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q}
        L (G := G) U c h co)) →
    Nonempty (StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t}
      (L.ops G.extension) S W (starScope L G dom))

end Langlands.Endoscopy.CoTempered
