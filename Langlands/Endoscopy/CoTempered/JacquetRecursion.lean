import Langlands.Endoscopy.CoTempered.JacquetInduction
import Langlands.Endoscopy.CoTempered.StarRecursiveModels

/-! # Jacquet induction at the two selected occurrences of a local system -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter JacquetBlocks
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q f₁ q₁ j₂ z₁ s₂ s₃

variable {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S}

/-- Packet rows at the actual ascent and predecessor. Only the full nonboundary
case requires the shape of the original ordinary parameter. -/
structure JacquetRecursion
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok)
    (P : c.X.Parabolics) (T : JacquetTable (L.table G.extension) W)
    (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L) : Prop where
  even : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA →
    ∀ τ, T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ →
      TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
      (Nonempty (JacquetInduction.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂}
        c C T D τ C.m ((C.t-C.d)/2)) ∧
        Nonempty (JacquetInduction.Original.{u,g,r,i,o,w,t,v,k,a,l} c c.blocks.weilFamily) ∧
        ∀ i, i ≤ (C.t-C.d)/2 → ∀ σ, T.system.ascend C.ρ C.d D.occ i = some σ →
          JacquetOccurrence.Outside T C.ρ σ) ∨
      Nonempty (JacquetEndpoint.Boundary.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁} c C T D)
  odd : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseB →
    ∀ τ, T.spectrum.prev C.ρ C.d D.occ = some τ →
      TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m →
      Nonempty (JacquetInduction.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃} c C T D τ (C.m-1) 0) ∧
      JacquetOccurrence.Outside T C.ρ τ

variable {L} {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok}
    {P : c.X.Parabolics} {T : JacquetTable (L.table G.extension) W}
    {D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L}

set_option maxHeartbeats 800000 in
/-- Supply both Jacquet branches with the same choice of Weil family. The
first derivative and the mixed branch retain their independent hypotheses. -/
theorem JacquetRecursion.models
    (H : JacquetRecursion.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃} L (G := G) c P T D)
    (rules : JacquetInduction.Rules.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁})
    (lemmas : StarModelLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁})
    (cancel : SimConjCancelStatement.{u,0}) (hL : BlockLambdaStatement.{u})
    (direct : DirectSumLStatement.{u}) (prev : T.Previous)
    (first : ¬ c.X.Almost P →
      letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
      Nonempty (StarFirstModel c.X c.X.D.factors.E.field P T D.occ))
    (mixed : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
      Nonempty (StarLiftC.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,z} L c C)) :
    StarRecursiveModels.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,f₁,q₁,j₂,z₁,max g r,s₂,s₃}
      L (G := G) c P T D where
  first := first
  mixed := mixed
  even := by
    intro h C ha τ hit param
    rcases H.even h C ha τ hit param with ⟨⟨A⟩,⟨O⟩,off⟩ | boundary
    · exact Or.inl ⟨JacquetInduction.modelA.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂}
        rules cancel hL lemmas.matchWeil direct lemmas.ordinary O A ha hit off⟩
    · exact Or.inr boundary
  odd := by
    intro h C hb τ hit param
    obtain ⟨⟨A⟩,off⟩ := H.odd h C hb τ hit param
    exact ⟨JacquetInduction.modelB.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃}
      rules c.blocks.weilFamily A hb prev hit off⟩

end Langlands.Endoscopy.CoTempered
