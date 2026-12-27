import Langlands.Endoscopy.Generic.KostantInduction
import Langlands.Endoscopy.Generic.WhittakerCosets

/-! # Generic packet induction from a double coset calculation -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p q k l d n s t y α β γ δ η θ

/-- At a nonsingleton source derive individual uniqueness from the double
coset geometry and the compact types in the transfer data. In family
induction the singleton calculation supplies its own functional bound. -/
def CosetInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M),
    (∀ (x : M) (w' : WhittakerDatum F (X.packet x).G),
      x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
      RelevantCosets (X.packet x).μ w'.U w'.χ →
      TablePackets.KostantSplits.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
        X x w' (X.LowerAt x) → (X.packet x).GenericAt w') ∧
    (∀ D : B.Transfers.{u,v,w,i,g,r,o,a},
      (∀ x : M, x.val.G.Tempered x.val.ψ → Fintype.card (X.packet x).Q.I = 1 →
        ∀ w', Subsingleton (X.packet x).G ∨
          (D.ECR1 x.val ∧ PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,δ,η,θ}
            B D x.val (X.packet x) w')) →
      (∀ x : M, x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
        ∀ w' : WhittakerDatum F (X.packet x).G, RelevantCosets (X.packet x).μ w'.U w'.χ ∧
          TablePackets.KostantSplits.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
            X x w' (fun _ => True)) →
      ∀ x : M, x.val.G.Tempered x.val.ψ → ∀ w' : WhittakerDatum F (X.packet x).G,
        UnitMultiplicity w'.U w'.χ (X.packet x).Q.π ∧ (X.packet x).GenericAt w')

end Langlands.Endoscopy.Generic
