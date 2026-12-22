import Langlands.Endoscopy.CoTempered.StarMatchedSteps
import Langlands.Endoscopy.CoTempered.StarFieldTests
import Langlands.Endoscopy.CoTempered.StarBoundedDistinguished
import Langlands.Endoscopy.CoTempered.SwapAssembly

/-! # Scalar action on the original packet from the bounded comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates GenericIntertwining
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q f₁ q₁ j₂ z₁ s₁ s₂ s₃ e₁ h z₂ j₃ d m₁ n₁ z₃ b₁ v₁ v₂

set_option maxHeartbeats 4000000

/-- The implications for restriction, row matching, the diagram on a
selected occurrence, the opposite induction and the maximal reduction. -/
structure StarMatchedApplicationLemmas : Prop where
  bound : StarBoundedStatement.{t,v,k,i,g,max g r,o,a}
  action : StarBoundedDistinguishedStatement.{t,v,k,i,g,max g r,o,a}
  matched : StarMatchedLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q,f₁,q₁,j₂,z₁,s₁,s₂,s₃}
  steps : StarMatchedStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q,f₁,q₁,j₂,z₁,s₁,s₂,s₃}
  field : StarFieldTestLemmas.{u,g,r,i,o,w,t,v,k,a,l,e₁,h}
  tests : StarFieldTestsStatement.{u,g,r,i,o,w,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁}
  assembly : SwapAssemblyStatement.{u,t,v,k,i,g,r,o,a,s,z₃,b₁,v₁,v₂}
  geometry : SwapAssemblyLemmas.{u,t,v,k,i,g,r,o,a,s,z₃,b₁,v₁,v₂}
  swap : SwapGeometryStatement.{t,v,k,i,g,max g r,o,a,s,z₃,u}
  charts : PacketChartsStatement.{t,v,k,i,g,max g r,o,a}
  reduction : ScalarReductionStatement.{t,v,k,i,g,max g r,o,a,s,z₃,i,u,o,i,max g ((max g r)+1)}

/-- Work with Jacquet rows and operator comparisons only within the degree
bound. The distinguished summands and scalar action are on the original
assignment, including the original occurrence sets. -/
def StarMatchedApplicationStatement : Prop :=
  StarMatchedApplicationLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q,f₁,q₁,j₂,z₁,s₁,s₂,s₃,e₁,h,z₂,j₃,d,m₁,n₁,z₃,b₁,v₁,v₂} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.PacketInput G → L.TemperedInput G → StarTablePairings L G →
    StarSpectral.InRange (L.transfer G.extension) G.degree →
    (∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)) →
    StandardRange (L.table G.extension) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
      (rows : StarRowModels (L := L) (G := G) U A)
      (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    let C := StarBounded.coordinates G.degree rows.coordinates
    StarBranchModels.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,f₁,q₁,j₂,z₁,s₁,s₂,s₃} R G F U' W →
    SwapAnalysis.{u,t,v,k,i,g,r,o,a,s,z₃} R G U' F.M →
    ∀ (Y : C.Charts (R.ops G.extension) G), ChartAnalysis.{t,v,k,i,g,max g r,o,a,b₁,v₁,v₂} Y →
    (∀ (x : Key G.extension), InRange G x → ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarOneDiagram.{u,g,r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N) →
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
