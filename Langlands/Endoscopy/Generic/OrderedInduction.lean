import Langlands.Endoscopy.Generic.TableOrdered

/-! # Induction on the standard dimension with ordered orbital tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p q k l d n s t y α β γ δ η θ

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace TablePackets
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
  (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)

/-- Each relevant sign has an ordered splitting in the given family,
with the lower inputs, product character identity and ordered orbital tests. -/
def OrderedSplits (x : M) (w' : WhittakerDatum F (X.packet x).G) (child : M → Prop) : Prop :=
  ∀ s₀ : A (B.P x.val).I, ConnectedSign (B.P x.val) s₀ →
    (B.P x.val).family.centralRelations.mkQ s₀ ≠ 0 →
    ∃ (T : Transfer.{u,v,w,g,max g (r+1),a} B.S) (C : B.Choice T x.val s₀)
      (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M),
      child ⟨_,hp⟩ ∧ child ⟨_,hn⟩ ∧ ProductECR B ((X.packet x).full w') (B.endoscopic C) ∧
      ∀ A, TableOrderedInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
        F B (X.packet x) w' (X.factors C hp hn A)

/-- Genericity at every datum on a smaller tempered factor. -/
def LowerGeneric (x y : M) : Prop :=
  B.C.dimension (B.P y.val).blocks < B.C.dimension (B.P x.val).blocks →
    y.val.G.Tempered y.val.ψ → ∀ w', (X.packet y).GenericAt w'

end TablePackets

/-- First the proper step at one datum. Then induction over a family, using
the principal identity only on nontrivial groups with singleton packets. -/
def OrderedInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M),
    (∀ (x : M) (w' : WhittakerDatum F (X.packet x).G),
      x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
      TablePackets.OrderedSplits.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
        X x w' (X.LowerGeneric x) → (X.packet x).AtMostOne w' ∧ (X.packet x).GenericAt w') ∧
    (∀ D : B.Transfers.{u,v,w,i,g,r,o,a},
      (∀ x : M, x.val.G.Tempered x.val.ψ → Fintype.card (X.packet x).Q.I = 1 →
        ∀ w', Subsingleton (X.packet x).G ∨
          (D.ECR1 x.val ∧ PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,δ,η,θ}
            B D x.val (X.packet x) w')) →
      (∀ x : M, x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
        ∀ w', TablePackets.OrderedSplits.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
          X x w' (fun _ => True)) →
      ∀ x : M, x.val.G.Tempered x.val.ψ → ∀ w' : WhittakerDatum F (X.packet x).G,
        UnitMultiplicity w'.U w'.χ (X.packet x).Q.π ∧ (X.packet x).GenericAt w')

end Langlands.Endoscopy.Generic
