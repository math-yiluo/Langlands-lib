import Langlands.Endoscopy.Generic.PrincipalCounts
import Langlands.Endoscopy.Generic.OrderedTable

/-! # Genericity from the two direct factors of each selected splitting -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket
open OrderedNormalization
universe u v w i g r o j b h z e a m p k l α β γ δ

namespace TablePackets
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
  (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)
  (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- Read the principal tests at the key of a side, transporting the specified
family of Whittaker data along its parameter equality. -/
def SideCountTests (y : M) {Q : ECR.Parameter.{u,v,w,i} B.C} (eq : B.P y.val = Q)
    {R : Type δ} (data : R → WhittakerDatum F
      (show ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S Q from eq ▸ X.packet y).G) :
    Prop := by
  cases eq
  exact (Fintype.card (X.packet y).Q.I = 1 ∧ Subsingleton (X.packet y).G) ∨
    D.ECR1 y.val ∧ CountTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,δ} B D y.val (X.packet y) data

/-- One regular comparison and the principal tests for just its two lists
of Whittaker data. -/
def DirectTests (x : M) (w' : WhittakerDatum F (X.packet x).G)
    {T : Transfer.{u,v,w,g,max g (r+1),a} B.S} {s : A (B.P x.val).I}
    (C : B.Choice T x.val s) : Prop :=
  ∃ (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M)
    (A : ProductData (X.side C.pos hp) (X.side C.neg hn))
    (R : Comparison.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,k,l}
      (X.packet x) w' (X.factors C hp hn A)),
    SideCountTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,p} X D ⟨_,hp⟩ C.pos.eq R.plus ∧
    SideCountTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,p} X D ⟨_,hn⟩ C.neg.eq R.minus

/-- One sign above each nonidentity connected class. Use ECR2 at the
base normalization and compare at the desired datum. -/
def DirectFactors (x : M) (w' : WhittakerDatum F (X.packet x).G) : Prop :=
  ∀ c : Multiplicative ((X.packet x).labels w').B, c ≠ 1 →
    ∃ s : A (B.P x.val).I, ConnectedSign (B.P x.val) s ∧
      (B.P x.val).family.centralRelations.mkQ s = ((X.packet x).labels w').q c.toAdd ∧
      (B.P x.val).family.centralRelations.mkQ s ≠ 0 ∧
      ProductCondition D x.val s ∧ ECR2Statement (B.packet x.val) (D.E x.val s) ∧
      ((w' = (X.packet x).w₀ ∧
        DirectTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,α,β,γ} X D x w' (D.choice x.val s)) ∨
        ∃ z₀ : ℂˣ, PairingScale B x.val s ((X.packet x).full w') z₀ ∧
          DirectTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,α,β,γ} X D x w' (choice D x.val s z₀))

end TablePackets

/-- Only principal tests at a singleton or at the direct factors of a larger
packet are needed. -/
def DirectCountsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : M) (w' : WhittakerDatum F (X.packet x).G),
    x.val.G.Tempered x.val.ψ →
    (Fintype.card (X.packet x).Q.I = 1 →
      Subsingleton (X.packet x).G ∨ D.ECR1 x.val ∧
        TableDetection.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ} B D x.val (X.packet x) w') →
    (1 < Fintype.card (X.packet x).Q.I →
      TablePackets.DirectFactors.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,α,β,γ} X D x w') →
    (X.packet x).GenericAt w'

end Langlands.Endoscopy.Generic
