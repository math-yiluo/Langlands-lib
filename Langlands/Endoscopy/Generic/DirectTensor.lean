import Langlands.Endoscopy.Generic.DirectCorollary
import Langlands.Endoscopy.Generic.OrderedTensor

/-! # Lower degree character identities for the ordered tensor -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket
universe u v w i g r o j b h z e a m p k l α β γ δ

namespace TablePackets
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
  (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)
  (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- Only the two side keys need regular comparisons and singleton tests.
The character identities are separate. -/
def SideTests (y : M) : Prop :=
  ∀ w' : WhittakerDatum F (X.packet y).G,
    (Fintype.card (X.packet y).Q.I = 1 →
      Subsingleton (X.packet y).G ∨
        TableDetection.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ} B D y.val (X.packet y) w') ∧
    (1 < Fintype.card (X.packet y).Q.I →
      ProperTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,α,β,γ} X D y w')

end TablePackets

/-- Apply the direct factor criterion at the two sides of a sign of the
original packet. No identity of the original degree is required. -/
def DirectTensorStatement : Prop :=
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
      (∀ y : M, y.val.G.degree < x.G.degree → y.val.G.Tempered y.val.ψ →
        D.ECR1 y.val ∧ (1 < Fintype.card (X.packet y).Q.I → D.ECR2 y.val)) →
      TablePackets.SideTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,α,β,γ} X D ⟨_,hp⟩ →
      TablePackets.SideTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,α,β,γ} X D ⟨_,hn⟩ →
      X.SideGeneric C.pos hp ∧ X.SideGeneric C.neg hn

end Langlands.Endoscopy.Generic
