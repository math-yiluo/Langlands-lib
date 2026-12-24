import Langlands.Endoscopy.CoTempered.OrderedSwap
import Langlands.Endoscopy.Classification.ProperInduction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical

universe u t v k i g r o a l f b d m n

set_option maxHeartbeats 3000000 in
/-- The ordered parabolic gives matching on every signed Weyl element for
one descent of the GL twists, including the split residual endpoint. -/
def OrderedTemperedMatchingStatement : Prop :=
  OrderedImageStatement.{t,v,k,i,g,max g r,o,a} → OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S}
    {I : OrderedSwap.Reflections B} {R : D.Operators} {x : Key K} {q : B.Presentation x}
    (C : OrderedSwap.Parabolic.{u,t,v,k,i,g,r,o,a,l,f,b,d} I A R q),
    let y := q.residual
    0 < q.t → B.Presents x → x.G.Tempered x.ψ → B.Presents y →
    (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ →
      D.ECR2 z ∧ ∀ h : OrderedSwap.Outer B z, (B.packet z).MultiplicityFree ∧
        OrderedSwap.Fibers.{t,v,k,i,g,r,o,m,n} I z h) →
    (B.C.kind (B.P x).group = .evenO → (B.P x).family.det (Packet.z _) = 0) ∧
    (y.G ≠ Index.splitEven 0 → ResidualComponent B y 0 1) ∧
    (∀ s, (y.G ≠ Index.splitEven 0 → ResidualComponent B y s (OrderedSwap.shift I y s)) ∧
      (y.G = Index.splitEven 0 → OrderedSwap.shift I y s = 1) ∧
      Generic.ProductECR B (B.packet y) (D.E y s)) ∧
    ∃ U : R.linear.Twists q, R.linear.Descends q C.θ C.T U ∧ R.SignedLifts q U ∧
      (∀ j, Function.Involutive (U.θ (q.gl j))) ∧
      ∀ w s, Nonempty (LeviProduct.Matching C.F w s (OrderedSwap.shift I y s) U)

end Langlands.Endoscopy.Tempered
