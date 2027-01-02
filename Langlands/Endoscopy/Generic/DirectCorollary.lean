import Langlands.Endoscopy.Generic.DirectCounts
import Langlands.Endoscopy.Generic.WhittakerConjugacy

/-! # Genericity from direct factorizations with fixed principal representatives -/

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

/-- A finite family on which principal tests are available and which
contains a conjugate representative for each datum used in the comparison.
A singleton on a subsingleton group needs no tests. -/
def SideRepresentatives (y : M) {Q : ECR.Parameter.{u,v,w,i} B.C} (eq : B.P y.val = Q)
    {R : Type δ} (data : R → WhittakerDatum F
      (show ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S Q from eq ▸ X.packet y).G) :
    Prop := by
  cases eq
  exact (Fintype.card (X.packet y).Q.I = 1 ∧ Subsingleton (X.packet y).G) ∨
    ∃ (n : ℕ) (rep : Fin n → WhittakerDatum F (X.packet y).G),
      CountTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,0} B D y.val (X.packet y) rep ∧
      ∀ r, ∃ j, (data r).Conjugate (rep j)

/-- A regular comparison with each family covered by principal representatives. -/
def RepresentativeTests (x : M) (w' : WhittakerDatum F (X.packet x).G)
    {T : Transfer.{u,v,w,g,max g (r+1),a} B.S} {s : A (B.P x.val).I}
    (C : B.Choice T x.val s) : Prop :=
  ∃ (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M)
    (A : ProductData (X.side C.pos hp) (X.side C.neg hn))
    (R : Comparison.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,k,l}
      (X.packet x) w' (X.factors C hp hn A)),
    SideRepresentatives.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,p} X D ⟨_,hp⟩ C.pos.eq R.plus ∧
    SideRepresentatives.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,p} X D ⟨_,hn⟩ C.neg.eq R.minus

/-- Geometric and normalization inputs for all proper connected signs.
The character identities are imposed separately. -/
def ProperTests (x : M) (w' : WhittakerDatum F (X.packet x).G) : Prop :=
  ∀ s : A (B.P x.val).I, ConnectedSign (B.P x.val) s →
    (B.P x.val).family.centralRelations.mkQ s ≠ 0 → ProductCondition D x.val s ∧
    ((w' = (X.packet x).w₀ ∧
      RepresentativeTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,α,β,γ} X D x w' (D.choice x.val s)) ∨
      ∃ z₀ : ℂˣ, PairingScale B x.val s ((X.packet x).full w') z₀ ∧
        RepresentativeTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,α,β,γ} X D x w' (choice D x.val s z₀))

end TablePackets

/-- The direct character identities used for a packet of size greater
than one. ECR1 is used on the two factor keys. -/
def ProperIdentities {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) : Prop :=
  ∀ s : A (B.P x).I, ConnectedSign (B.P x) s → (B.P x).family.centralRelations.mkQ s ≠ 0 →
    ECR2Statement (B.packet x) (D.E x s) ∧
    D.ECR1 (D.choice x s).pos.key ∧ D.ECR1 (D.choice x s).neg.key

/-- Conditional nonarchimedean corollary with principal tests up to
conjugacy and character identities only for the direct splittings. -/
def DirectCorollaryStatement : Prop :=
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
      TablePackets.ProperTests.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,α,β,γ} X D x w') →
    (1 < Fintype.card (X.packet x).Q.I → ProperIdentities D x.val) →
    (X.packet x).GenericAt w'

end Langlands.Endoscopy.Generic
