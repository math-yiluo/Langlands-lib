import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.CoTempered.OrderedSwap

/-! # Ordered transfer with component-tempered input -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered
open PacketTable.Transfers
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart
open scoped Classical
universe u t v k i g r o a l f b d s z j m n

set_option maxHeartbeats 2800000 in
/-- The paired identities and ordered transfers for the local scalar comparison. -/
def ComponentOrderedSwapStatement : Prop :=
  OrderedAubertStatement.{t,v,k,i,g,max g r,o,a,s} →
  OrderedImageStatement.{t,v,k,i,g,max g r,o,a} → OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.ComponentTemperedInput G → (L.table G.extension).TrivialEndpoint →
    ∀ (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      U.Assigned → U.Star → U.Virtual → ∀ (_C : PacketCoordinates (L.table G.extension))
      {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (M : (L.table G.extension).Models) (I : OrderedSwap.Reflections (L.table G.extension)),
      OrderedSwap.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d,s,z,j,m,n} L G U A M I →
      (∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)) ∧
      SwapAnalysis.{u,t,v,k,i,g,r,o,a,s,z} L G U A.M ∧
      ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
        p.residual.G.CoTempered p.residual.ψ ∧
        ∀ s, Generic.ProductECR (L.table G.extension) ((L.table G.extension).packet p.residual)
          ((L.transfer G.extension).E p.residual s)

end Langlands.Endoscopy.CoTempered
