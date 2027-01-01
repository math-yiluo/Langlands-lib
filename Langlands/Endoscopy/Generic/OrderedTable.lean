import Langlands.Endoscopy.Generic.OrderedNormalization
import Langlands.Endoscopy.Generic.OrderedValue
import Langlands.Endoscopy.Generic.PrincipalCalibration

/-! # Generic pairing from the character identities of a fixed table -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket
open OrderedNormalization

universe u v w i g r o j b h z e a m p q k l d n s t y α β γ δ η θ

namespace TablePackets
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
  (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)
  (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- The trivial singleton or a comparison with the principal twisted character. -/
def PrincipalAt (x : M) (v₀ : WhittakerDatum F (X.packet x).G) : Prop :=
  (Fintype.card (X.packet x).Q.I = 1 ∧ Subsingleton (X.packet x).G) ∨
    D.ECR1 x.val ∧ PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,δ,η,θ}
      B D x.val (X.packet x) v₀

/-- A product realization and the regular comparison for the specified transfer. -/
def OrderedTestAt (x : M) (v₀ : WhittakerDatum F (X.packet x).G)
    {T : Transfer.{u,v,w,g,max g (r+1),a} B.S} {s₀ : A (B.P x.val).I}
    (C : B.Choice T x.val s₀) : Prop :=
  ∃ (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M)
    (A : ProductData (X.side C.pos hp) (X.side C.neg hn)),
    TableOrderedInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
      F B (X.packet x) v₀ (X.factors C hp hn A)

/-- One sign per nonidentity class, with pure ECR2 always on the table packet.
At the base datum one can use the original tests directly. -/
def NormalizedFactors (x : M) (v₀ : WhittakerDatum F (X.packet x).G) : Prop :=
  ∀ c : Multiplicative ((X.packet x).labels v₀).B, c ≠ 1 →
    ∃ s₀ : A (B.P x.val).I, ConnectedSign (B.P x.val) s₀ ∧
      (B.P x.val).family.centralRelations.mkQ s₀ = ((X.packet x).labels v₀).q c.toAdd ∧
      (B.P x.val).family.centralRelations.mkQ s₀ ≠ 0 ∧
      ProductCondition D x.val s₀ ∧ ECR2Statement (B.packet x.val) (D.E x.val s₀) ∧
      ((v₀ = (X.packet x).w₀ ∧
        OrderedTestAt.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} X x v₀
          (D.choice x.val s₀)) ∨
        ∃ u₀ : ℂˣ, PairingScale B x.val s₀ ((X.packet x).full v₀) u₀ ∧
          OrderedTestAt.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} X x v₀
            (choice D x.val s₀ u₀))

/-- The identities and comparison data needed strictly below a degree bound. -/
def OrderedBelow (N : ℕ) : Prop :=
  ∀ x : M, x.val.G.degree < N → x.val.G.Tempered x.val.ψ →
    ∀ v₀ : WhittakerDatum F (X.packet x).G,
      (Fintype.card (X.packet x).Q.I = 1 →
        PrincipalAt.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,δ,η,θ} X D x v₀) ∧
      (1 < Fintype.card (X.packet x).Q.I →
        NormalizedFactors.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} X D x v₀)

end TablePackets

/-- At one nonsingleton key, smaller uniqueness can also come directly from
principal comparison. In the uniform descent only singletons need that comparison. -/
def OrderedTableStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M) (D : B.Transfers.{u,v,w,i,g,r,o,a}),
    let result := fun (x : M) (v₀ : WhittakerDatum F (X.packet x).G) =>
      UnitMultiplicity v₀.U v₀.χ (X.packet x).Q.π ∧ (X.packet x).GenericAt v₀
    (∀ (x : M) (v₀ : WhittakerDatum F (X.packet x).G),
      x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
      TablePackets.NormalizedFactors.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} X D x v₀ →
      ((∀ y : M, X.LowerUnique x y) ∨
        (∀ y : M, y.val.G.degree < x.val.G.degree → y.val.G.Tempered y.val.ψ →
          ∀ v₁, TablePackets.PrincipalAt.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,δ,η,θ} X D y v₁)) →
      result x v₀) ∧
    (∀ N : ℕ, TablePackets.OrderedBelow.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y,α,β,γ,δ,η,θ}
      X D N → ∀ x : M, x.val.G.degree < N → x.val.G.Tempered x.val.ψ → ∀ v₀, result x v₀)

end Langlands.Endoscopy.Generic
