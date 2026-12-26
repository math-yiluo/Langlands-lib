import Langlands.Endoscopy.Generic.KostantComparison
import Langlands.Endoscopy.Generic.PrincipalCalibration
import Langlands.Endoscopy.Generic.TableInduction

/-! # Signed transfer in the nonsingleton step and induction on the standard dimension -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p q k l d n s t y α β γ δ η θ

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Uniqueness up to scalars for a member, allowing the space to be zero. -/
def ClassicalPacket.AtMostOne {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C} (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G) : Prop :=
  ∀ i, ∀ Ω ℓ : functionals w'.U w'.χ (X.Q.π i), Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω

namespace TablePackets
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
  (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)

/-- Each relevant sign has an ordered splitting in the given family,
with the prescribed lower inputs, product character identity and charts. -/
def KostantSplits (x : M) (w' : WhittakerDatum F (X.packet x).G) (child : M → Prop) : Prop :=
  ∀ s₀ : A (B.P x.val).I, ConnectedSign (B.P x.val) s₀ →
    (B.P x.val).family.centralRelations.mkQ s₀ ≠ 0 →
    ∃ (T : Transfer.{u,v,w,g,max g (r+1),a} B.S) (C : B.Choice T x.val s₀)
      (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M),
      child ⟨_,hp⟩ ∧ child ⟨_,hn⟩ ∧ ProductECR B ((X.packet x).full w') (B.endoscopic C) ∧
      ∀ A, let Y := X.factors C hp hn A
           ∃ (H : TableChart B (X.packet x) w') (J : TableChart B Y.pos Y.pos.w₀)
             (L : TableChart B Y.neg Y.neg.w₀),
             ∀ U V N, H.Realizes U → J.Realizes V → L.Realizes N →
             KostantInputs.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
               F (X.packet x) w' Y U V N

/-- Both lower hypotheses are used only at strictly smaller tempered keys. -/
def LowerAt (x y : M) : Prop :=
  B.C.dimension (B.P y.val).blocks < B.C.dimension (B.P x.val).blocks →
    y.val.G.Tempered y.val.ψ → ∀ w', (X.packet y).AtMostOne w' ∧ (X.packet y).GenericAt w'

end TablePackets

/-- First the proper step at one datum. Then induction over a family, using
the principal identity only on nontrivial groups with singleton packets. -/
def KostantInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M),
    (∀ (x : M) (w' : WhittakerDatum F (X.packet x).G),
      x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
      (X.packet x).AtMostOne w' →
      TablePackets.KostantSplits.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
        X x w' (X.LowerAt x) → (X.packet x).GenericAt w') ∧
    (∀ D : B.Transfers.{u,v,w,i,g,r,o,a},
      (∀ x : M, x.val.G.Tempered x.val.ψ → Fintype.card (X.packet x).Q.I = 1 →
        ∀ w', (Subsingleton (X.packet x).G ∧ (X.packet x).AtMostOne w') ∨
          (D.ECR1 x.val ∧ PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,δ,η,θ}
            B D x.val (X.packet x) w')) →
      (∀ x : M, x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
        ∀ w', (X.packet x).AtMostOne w' ∧
          TablePackets.KostantSplits.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
            X x w' (fun _ => True)) →
      ∀ x : M, x.val.G.Tempered x.val.ψ → ∀ w' : WhittakerDatum F (X.packet x).G,
        UnitMultiplicity w'.U w'.χ (X.packet x).Q.π ∧ (X.packet x).GenericAt w')

end Langlands.Endoscopy.Generic
