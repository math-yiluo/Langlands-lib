import Langlands.Endoscopy.CoTempered.StarBranches
import Langlands.Endoscopy.CoTempered.FirstWitnessSpectrum
import Langlands.Endoscopy.CoTempered.FirstWitnessInputs
import Langlands.Endoscopy.CoTempered.JacquetModelA
import Langlands.Endoscopy.CoTempered.JacquetModelB

/-! # First derivatives and recursive models on a chosen Jacquet row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter JacquetBlocks
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q f₁ q₁ j₂ z₁ s₁ s₂ s₃

/-- Representation data for the first derivative on the actual tempered occurrence.
The comparison with Jacquet multiplicities involves just the first operator. -/
structure StarFirstModel {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (X : StarCaseData.{u,g,r,i,o,w} W) (E : Type u) [Field E] [TopologicalSpace E]
    (P : ClassicalParabolics E X.D.G₀) (T : JacquetTable B W) (σ : TableOcc B) where
  F : LocalFieldData E
  rep : SmoothRep.{0,g,r} ℂ X.D.G₀
  model : HEq ((B.Y.group σ.code.1).model σ.code.2) rep
  attached : W → ∀ k, SmoothRep.{0,u,r} ℂ (GeneralLinear k E) → Prop
  twist : ∀ k, 0 < k → ∀ ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear k E), ρ.IsIrreducible →
    GeneralLinear.IsSupercuspidal ρ.representation →
    ∃ (ρ₀ : SmoothRep.{0,u,r} ℂ (GeneralLinear k E)) (x : ℝ), ρ₀.IsIrreducible ∧
      GeneralLinear.IsSupercuspidal ρ₀.representation ∧ IsUnitarizable ρ₀.representation ∧
      IsDetTwist F ρ.representation ρ₀.representation x
  aubert : P.AubertExponentReflection F X.D.π₀ rep
  casselman : P.CasselmanNonnegative F rep
  parity : ∀ x, P.OccursTwist F rep (fun _ _ => True) x →
    ∃ h, (∃ d, (h,d) ∈ X.φ₀) ∧ P.OccursTwist F rep (attached h) x ∧ ∃ m : ℤ, 2 * x = m
  support : ∀ h (d : ℕ), 2 ≤ d → P.OccursTwist F rep (attached h) (((d : ℝ) - 1) / 2) →
    (h,d) ∈ X.φ₀
  detects : T.spectrum.DetectsFirst σ P F attached rep

/-- Comparison lemmas used for the ordered induction, the endpoint and the
ordinary residual parameter in cases (a) and (b). -/
structure StarModelLemmas : Prop where
  select : JacquetSelectStatement.{u,g,max g r,i,o,t,v,k,a,l}
  trace : JacquetTraceRowsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s}
  good : StarGoodBlocksStatement.{u,g,max g r,i,o,max u 1,t,v,k}
  marks : JacquetMarksStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁}
  word : JacquetWordStatement.{f₁,q₁,max ((max g r)+1) v}
  insert : JacquetInsertionStatement.{g,max g r,l,z₁,j₂}
  ordinary : JacquetOrdinaryStatement.{u,g,max g r,i,o,w,t,v,k,a,l}
  matchWeil : InitialWeilMatchStatement.{u,w}
  sum : InitialFamilySumStatement.{u,w}
  projection : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v}
  ambient : JacquetAmbientStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s}

/-- Input models only at the actual outputs of the non-initial cases.
The two alternatives in case (a) include the empty residual endpoint. -/
structure StarRecursiveModels {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok)
    (P : c.X.Parabolics) (T : JacquetTable (L.table G.extension) W)
    (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L) : Prop where
  first : ¬ c.X.Almost P →
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    Nonempty (StarFirstModel c.X c.X.D.factors.E.field P T D.occ)
  even : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA →
    ∀ τ, T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ →
      TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
      Nonempty (JacquetModelA.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₁,s₂} c C T D τ) ∨
      Nonempty (JacquetEndpoint.Boundary.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁} c C T D)
  odd : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseB →
    ∀ τ, T.spectrum.prev C.ρ C.d D.occ = some τ →
      TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m →
      Nonempty (JacquetModelB.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₁,s₂,s₃} c C T D τ)
  mixed : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
    Nonempty (StarLiftC.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,z} L c C)

set_option maxHeartbeats 2000000 in
/-- Combine the recursive models with the initial rows at the same swap. -/
def StarRecursiveModelsStatement : Prop :=
  StarModelLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁} →
  StarShapeStatement.{u,g,max g r,i,o,w,t,v,k} → DirectSumLStatement.{u} →
  JacquetCriterionStatement.{w,max o t,max ((max g r)+1) v,i,o,(max g r)+1} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok)
    (P : c.X.Parabolics) (T : JacquetTable (L.table G.extension) W)
    (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L), T.Previous →
    StarRecursiveModels.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,f₁,q₁,j₂,z₁,s₁,s₂,s₃}
      L (G := G) c P T D →
    (c.X.Almost P → ∃ H : InitialTableInputs.{u,g,max g r,i,o,w,t,v,k,a,l,s,q} c P T D,
      Nonempty (InitialOrdinaryRow c P T D H) ∧
      ((L.table G.extension).C.goodType ((L.table G.extension).P c.key).group (c.pres.gl c.T.j) →
        Nonempty (InitialSameTable c P T D H))) →
    StarBranchInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q} L (G := G) c P T D

end Langlands.Endoscopy.CoTempered
