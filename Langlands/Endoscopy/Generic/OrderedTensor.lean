import Langlands.Endoscopy.Generic.OrderedTable
import Langlands.Endoscopy.Tempered.SelectedTensorStatement

/-! # Tensor packets from strictly smaller degrees -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ClassicalPacket

universe u v w i g r o j b h z e a m p q k l d n s t y α β γ δ η θ p₁ p₂

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace TablePackets
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
  (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)

/-- The lower degree generic packet assertion used in the local intertwining argument. -/
def GenericBelow (N : ℕ) : Prop :=
  ∀ x : M, x.val.G.degree < N → x.val.G.Tempered x.val.ψ →
    ∀ v₀ : WhittakerDatum F (X.packet x).G, (X.packet x).GenericAt v₀

/-- Transport both the packet equality and genericity to the parameter
of the specified twisted side. -/
def SideGeneric {x : Key K} {Z : Multiset B.C.Block} (L : B.Side x Z) (hL : L.key ∈ M) : Prop :=
  let Y := X.side L hL
  L.key.G.degree < x.G.degree ∧ L.key.G.Tempered L.key.ψ ∧
    Y.full Y.w₀ = (L.eq ▸ B.packet L.key) ∧ ∀ v₀ : WhittakerDatum F Y.G, Y.GenericAt v₀

end TablePackets

/-- The two transported packets for any nonzero component class or any
ordered pair of positive degrees, including at a zero component class. -/
def OrderedTensorStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (s₀ : A (B.P x).I),
    let C := D.choice x s₀
    ∀ (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M), TemperedBlocks (B.P x) →
      ((B.P x).family.centralRelations.mkQ s₀ ≠ 0 ∨
        (0 < C.pos.key.G.degree ∧ 0 < C.neg.key.G.degree)) →
      (X.GenericBelow x.G.degree ∨
        TablePackets.OrderedBelow.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y,α,β,γ,δ,η,θ}
          X D x.G.degree) →
      X.SideGeneric C.pos hp ∧ X.SideGeneric C.neg hn

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
/-- Use the two conclusions for the sign of the word at a table place.
The factor charts, product realization and the two lists of data remain the
ones supplied to this constructor. -/
def orderedTensorPackets (P : TablePlace.{u,v,w,i,g,r,o,a}) {M : Set (Key P.K)}
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F P.B M)
    (hp : (P.D.choice P.x (P.p.component P.z)).pos.key ∈ M)
    (hn : (P.D.choice P.x (P.p.component P.z)).neg.key ∈ M)
    (sides : X.SideGeneric (P.D.choice P.x (P.p.component P.z)).pos hp ∧
      X.SideGeneric (P.D.choice P.x (P.p.component P.z)).neg hn)
    (product : ProductData (X.side (P.D.choice P.x (P.p.component P.z)).pos hp)
      (X.side (P.D.choice P.x (P.p.component P.z)).neg hn))
    (first : TableChart P.B (X.side (P.D.choice P.x (P.p.component P.z)).pos hp)
      (X.side (P.D.choice P.x (P.p.component P.z)).pos hp).w₀)
    (second : TableChart P.B (X.side (P.D.choice P.x (P.p.component P.z)).neg hn)
      (X.side (P.D.choice P.x (P.p.component P.z)).neg hn).w₀)
    {R : Type p₁} {S : Type p₂} [Fintype R] [Fintype S]
    (plus : R → WhittakerDatum F (X.side (P.D.choice P.x (P.p.component P.z)).pos hp).G)
    (minus : S → WhittakerDatum F (X.side (P.D.choice P.x (P.p.component P.z)).neg hn).G) :
    P.TensorPackets.{u,v,w,i,g,r,o,a,h,j,b,z,e,p₁,p₂} where
  F := F
  left := X.side (P.D.choice P.x (P.p.component P.z)).pos hp
  right := X.side (P.D.choice P.x (P.p.component P.z)).neg hn
  pos := sides.1.2.2.1
  neg := sides.2.2.2.1
  product := product
  first := first
  second := second
  R := R
  S := S
  plus := plus
  minus := minus
  genericLeft b₀ := sides.1.2.2.2 (plus b₀)
  genericRight b₀ := sides.2.2.2.2 (minus b₀)

end Langlands.Endoscopy.Generic
