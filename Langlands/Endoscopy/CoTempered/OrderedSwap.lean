import Langlands.Endoscopy.CoTempered.OrderedLevi
import Langlands.Endoscopy.Tempered.ResidualActionStatement

/-! # Ordered transfer on both sides of the block exchange -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered
open PacketTable.Transfers
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart
open scoped Classical
universe u t v k i g r o a l f b d s z j m n

namespace OrderedSwap
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}

def Outer (B : PacketTable.{t,v,k,i,g,max g r,o} K) (x : Key K) : Prop :=
  B.C.kind (B.P x).group = .evenO ∧ x.G ≠ Index.splitEven 0

abbrev Reflections (B : PacketTable.{t,v,k,i,g,max g r,o} K) :=
  ∀ x, Outer B x → IndexTwo (B.group x).identity.toSubgroup

def shift (I : Reflections B) (x : Key K) (s : A (B.P x).I) : (B.group x).X :=
  if h : Outer B x then (if s ∈ (B.P x).family.plus then 1 else (I x h).ε) else 1

/-- The full labeling is bijective. Its connected labels have fibers
consisting of a representation and its determinant twist. -/
def Fibers (I : Reflections B) (x : Key K) (h : Outer B x) : Prop :=
  B.PairingBijection x ∧ ∃ (J : Type m) (_ : Fintype J)
    (C : Generic.ConnectedLabels.{t,v,k,i,g,max g (max g r+1),o,m,n} (B.packet x) J),
    Function.Injective C.η ∧
    (∀ a, ∃ c, Nonempty ((packetRep B x c).Equiv (twist (I x h).character (packetRep B x a)))) ∧
    (∀ a c, C.ρ c = C.ρ a ↔ c = a ∨
      Nonempty ((packetRep B x c).Equiv (twist (I x h).character (packetRep B x a))))

/-- Unpaired data and orbital formulas, with no packet action assumption. -/
structure Parabolic (I : Reflections B) (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S)
    (R : D.Operators) {x : Key K} (p : B.Presentation x) where
  unpaired : ∃ na : NonarchimedeanGroup (B.group x).X,
    letI := na
    ∀ c : p.Class, ∃ (Z : R.GenericRealization p c)
      (H : ArthurOperatorData.{g,max g r,u,f,b,0} (Z.model.rep (R.linear.inducing p c))
        Z.lift Z.scalar Z.family),
      HEq H.lifts.F A.P.F ∧ HEq H.lifts.E (baseExtension A.P.F) ∧ HEq H.lifts.ψ A.ψF
  θ : ∀ b, MulAut (R.linear.points b)
  T : R.linear.Sources p θ
  F : R.LeviFactors p
  involution : ∀ j, Function.Involutive (θ (p.gl j))
  lift : ∀ w m, (R.lift p w).act m =
    (fun j => SignedTensor.entry (fun b => ⇑(θ b)) (SignedTensor.source w.preserves j)
      (w.flip j) (m.1 (w.perm.symm j)), m.2)
  Y : ∀ s, D.OrderedCuts p.residual s
  geometry : ∀ s, OrderedResidual.Geometry (Y s)
  orbit : ∀ U, R.linear.Descends p θ T U → ∀ w s,
    Nonempty (OrderedLevi.Orbital.{t,v,k,i,g,r,o,a,d} F U w (Y s) (shift I p.residual s))

set_option maxHeartbeats 2800000 in
/-- Local inputs for all the parabolics used in the exchange. The connected
fiber comparison is required only for tempered parameters. -/
structure Data (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (M : (L.table G.extension).Models) (I : Reflections (L.table G.extension)) : Prop where
  duality : U.J = (L.table G.extension).duality M
  rows : ∀ x h co, PacketTable.AubertFamily.OrderedData (L.transfer G.extension) A.M M
    (U.source x h co).swap
  fibers : ∀ (x : Key G.extension), x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
    ∀ h, Fibers.{t,v,k,i,g,r,o,m,n} I x h
  terminal : ∀ x h co (ho : Outer (L.table G.extension) x),
    let X := (U.source x h co).swap
    ∀ (d : (L.table G.extension).S.DetTwist ((L.table G.extension).P X.original).group)
      (b c : X.old.Occ), ((L.table G.extension).packet X.original).label c =
        d.twist (((L.table G.extension).packet X.original).label b) →
      TerminalDeterminant.Pair.{g,r,j} (I x ho) (M ((L.table G.extension).P x).group)
        (X.old.label b) (X.old.label c)
  operators : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    Nonempty (Parabolic.{u,t,v,k,i,g,r,o,a,l,f,b,d} I A (L.ops G.extension) p)
  pairs : ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
      (co : p.residual.G.CoTempered p.residual.ψ),
    let X := U.source x hx.bound hx.2
    let Y := U.source p.residual ((residualBound p).trans hx.bound) co
    ∀ (q : (L.table G.extension).Presentation X.swap.original) (ht : q.t = p.t)
      (h : q.residual = Y.swap.original),
      (∀ j, A.M.Swapped (p.gl (Fin.cast ht j)) (q.gl j)) →
      MatchedInductions.{t,v,k,i,g,r,o,a,s,z} X U.J p Y q (L.ops G.extension) h ∧
      (p.t = 1 → Nonempty (Parabolic.{u,t,v,k,i,g,r,o,a,l,f,b,d} I A (L.ops G.extension) q))

end OrderedSwap

set_option maxHeartbeats 2800000 in
/-- The paired identities and ordered transfers for the local scalar comparison. -/
def OrderedSwapStatement : Prop :=
  OrderedAubertStatement.{t,v,k,i,g,max g r,o,a,s} →
  OrderedImageStatement.{t,v,k,i,g,max g r,o,a} → OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.TemperedInput G → (L.table G.extension).TrivialEndpoint →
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
