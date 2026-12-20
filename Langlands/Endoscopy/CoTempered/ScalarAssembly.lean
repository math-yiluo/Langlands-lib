import Langlands.Endoscopy.CoTempered.PacketCharts
import Langlands.Endoscopy.CoTempered.SwapGeometry
import Langlands.Endoscopy.CoTempered.StarTests

/-! # From the co-tempered induction and diagram models to the scalar relation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates

universe u g r i o w t v k a l d e h f b j m n s z

variable {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))

theorem PacketCoordinates.InRange.bound {K : Option (Quadratic V)} {x : Key K}
    {G : Index (Quadratic V)} (hx : InRange G x) : x.G.degree ≤ G.degree :=
  hx.1.elim (fun h => le_of_eq (congrArg Index.degree h)) Nat.le_of_lt

set_option maxHeartbeats 2000000 in
/-- Common geometric and analytic inputs on the local packet table. The
induction comparison precedes the choice of a co-tempered splitting. The
diagram data are needed only at the one-block parabolics. -/
structure ScalarModels
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (A : PacketCoordinates (L.table G.extension)) where
  charts : A.Charts (L.ops G.extension) G
  factors : Factors charts
  normalized : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    Normalized (L.ops G.extension) p ∧ ResidualScalars (L.ops G.extension) p
  swap : ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x),
    ∃ Z : SwapGeometry (L.ops G.extension) U hx.bound hx.2 p,
      p.t = 1 → SwapGeometry.Reflection.{t,v,k,i,g,max g r,o,a,s,z} Z
  diagram : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    p.t = 1 → ∀ N, (L.ops G.extension).Realizes p N →
    Nonempty (StarStage.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n} L p N)

set_option maxHeartbeats 2000000 in
/-- Application of the diagram and induction argument to every co-tempered
parameter of the specified group on the same local system. -/
def ScalarAssemblyStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.PacketInput G → L.TemperedInput G →
    (∀ H : Index (Quadratic V), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
      (L.table H.extension).PairingBijection (H.key φ)) →
    ∀ (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      U.Assigned → ∀ (A : PacketCoordinates (L.table G.extension)),
      ScalarModels.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n,s,z} L G U A →
      ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
