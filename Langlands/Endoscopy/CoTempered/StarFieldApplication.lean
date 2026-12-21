import Langlands.Endoscopy.CoTempered.StarFieldEquation
import Langlands.Endoscopy.CoTempered.StarMixed
import Langlands.Endoscopy.CoTempered.SwapAssembly

/-! # Applying the common-field equation to the paired operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates GenericIntertwining
open scoped Classical
universe u g r i o w t v k a l e h f b j m n s n₁ f₁ j₁ q z b₁ v₁ v₂ z₁ j₂ m₂ n₂

set_option maxHeartbeats 3000000

/-- Implications used in the passage from the mixed comparison to the scalar relation. -/
structure StarFieldApplicationLemmas : Prop where
  field : StarFieldEquationLemmas.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,n₁,f₁,j₁,q}
  equation : StarFieldEquationStatement.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,n₁,f₁,j₁,q}
  product : NormalizedProductOnStatement.{g,max g r}
  mixed : StarMixedStatement.{u,g,r,i,o,t,v,k,a,l,z₁,j₂,m₂,n₂}
  assembly : SwapAssemblyStatement.{u,t,v,k,i,g,r,o,a,s,z,b₁,v₁,v₂}
  geometry : SwapAssemblyLemmas.{u,t,v,k,i,g,r,o,a,s,z,b₁,v₁,v₂}
  swap : SwapGeometryStatement.{t,v,k,i,g,max g r,o,a,s,z,u}
  charts : PacketChartsStatement.{t,v,k,i,g,max g r,o,a}
  reduction : ScalarReductionStatement.{t,v,k,i,g,max g r,o,a,s,z,i,u,o,i,max g ((max g r)+1)}

/-- Comparisons on the fixed field. The mixed family is needed only at
the selected marks, with the paired operator of the actual induction. -/
structure StarFieldComparisons {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (W : Type w) [DecidableEq W] : Prop where
  labels : Nonempty (W ≃ A.P.Label)
  rows : ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))),
    ∀ h co, Nonempty (StarRowInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n,q}
      L (G := G) U c h co)
  standard : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    p.t = 1 → ∀ (N : p.Counts), (L.ops G.extension).Realizes p N →
    (∃ j₀, A.Rows N j₀) ∧ StarFieldDeletions.{u,g,r,i,o,t,v,k,a,l,e,h} L A N
  mixed : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    ∀ (N : p.Counts), (L.ops G.extension).Realizes p N →
    ∀ {d : ((L.table G.extension).packet p.residual).Occ}
      {I : StarInducing.{u,g,max g r,i,o,t,v,k} p} {Q : StarSource I S d}
      (Y : StarSelection (L.ops G.extension) N Q), A.domain (L.ops G.extension) Y.mark →
      ExistenceInputs N S Y.mark.ρ Y.X.factors.a Y.X.factors.b →
      StarMixedAt.{u,g,r,i,o,t,v,k,a,l,z₁,j₂,m₂,n₂} L Y.key Y.mark.hnt Y.paired

/-- Apply the equation and mixed diagram at each inducing occurrence, then
transport the resulting action through the splittings and parabolic towers. -/
def StarFieldApplicationStatement : Prop :=
  StarFieldApplicationLemmas.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,n₁,f₁,j₁,q,z,b₁,v₁,v₂,z₁,j₂,m₂,n₂} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.PacketInput G → L.TemperedInput G →
    (∀ H : Index (Quadratic V), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
      (L.table H.extension).PairingBijection (H.key φ)) →
    (∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)) →
    ∀ (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      U.Assigned → ∀ (C : PacketCoordinates (L.table G.extension))
      {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (W : Type w) [DecidableEq W], StandardRange (L.table G.extension) →
      SwapAnalysis.{u,t,v,k,i,g,r,o,a,s,z} L G U A.M →
      ∀ (Y : C.Charts (L.ops G.extension) G), ChartAnalysis.{t,v,k,i,g,max g r,o,a,b₁,v₁,v₂} Y →
      StarFieldComparisons.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,n₁,f₁,j₁,q,z₁,j₂,m₂,n₂} L G U A W →
      (∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
        p.t = 1 → ∀ N, (L.ops G.extension).Realizes p N →
        ∀ D : (L.ops G.extension).Splitting p N, (L.ops G.extension).Distinguished p N D) ∧
      ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
