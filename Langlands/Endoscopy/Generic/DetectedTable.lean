import Langlands.Endoscopy.Generic.OrderedTable
import Langlands.Endoscopy.Generic.TableDetection

/-! # Ordered descent using bounded principal tests at singleton packets -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ClassicalPacket

universe u v w i g r o j b h z e a m p q k l d n s t y α β γ

namespace TablePackets
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
  (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)
  (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- At a singleton only a nonvanishing test is needed on the principal side. -/
def DetectionInputs (x : M) (v₀ : WhittakerDatum F (X.packet x).G) : Prop :=
  (Fintype.card (X.packet x).Q.I = 1 →
    Subsingleton (X.packet x).G ∨ D.ECR1 x.val ∧
      TableDetection.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ} B D x.val (X.packet x) v₀) ∧
  (1 < Fintype.card (X.packet x).Q.I →
    NormalizedFactors.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} X D x v₀)

/-- Comparison hypotheses strictly below a bound. -/
def DetectionBelow (N : ℕ) : Prop :=
  ∀ x : M, x.val.G.degree < N → x.val.G.Tempered x.val.ψ →
    ∀ v₀, DetectionInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y,α,β,γ} X D x v₀

end TablePackets

/-- All data below a degree bound, and a single datum at the boundary. -/
def DetectedTableStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (N : ℕ), TablePackets.DetectionBelow.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y,α,β,γ}
      X D N →
    let result := fun (x : M) (v₀ : WhittakerDatum F (X.packet x).G) =>
      UnitMultiplicity v₀.U v₀.χ (X.packet x).Q.π ∧ (X.packet x).GenericAt v₀
    (∀ x : M, x.val.G.degree < N → x.val.G.Tempered x.val.ψ → ∀ v₀, result x v₀) ∧
    (∀ (x : M) (v₀ : WhittakerDatum F (X.packet x).G),
      x.val.G.degree = N → x.val.G.Tempered x.val.ψ →
      TablePackets.DetectionInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y,α,β,γ}
        X D x v₀ → result x v₀)

end Langlands.Endoscopy.Generic
