import Langlands.Endoscopy.Generic.OrderedProduct
import Langlands.Endoscopy.Generic.OrderedValue

/-! # Genericity using ECR2 on proper ordered factorizations -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p q k l d n s t y α β γ δ η θ

namespace TablePackets
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
  (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)

/-- Strong genericity for the product packet at all pairs of Whittaker data. -/
def PairGeneric (x₁ x₂ : M) : Prop :=
  let Y := X.packet x₁
  let Z := X.packet x₂
  ∀ (v₁ : WhittakerDatum F Y.G) (v₂ : WhittakerDatum F Z.G),
    SmoothStrong (v₁.U.prod v₂.U) (prodCharacter v₁.χ v₂.χ)
      (fun i : Y.Q.I × Z.Q.I => MixedProductTensor.external (Y.Q.π i.1) (Z.Q.π i.2))
      (fun i (c : Y.T × Z.T) => (Y.d v₁).value i.1 c.1 * (Z.d v₂).value i.2 c.2)

/-- A choice of proper factorization for each nonidentity connected class.
The identity is on a single matching pair of factor tests. -/
def OrderedFactors (x : M) (w' : WhittakerDatum F (X.packet x).G) (lower : M → M → Prop) : Prop :=
  ∀ c : Multiplicative ((X.packet x).labels w').B, c ≠ 1 →
    ∃ s₀ : A (B.P x.val).I, ConnectedSign (B.P x.val) s₀ ∧
      (B.P x.val).family.centralRelations.mkQ s₀ = ((X.packet x).labels w').q c.toAdd ∧
      (B.P x.val).family.centralRelations.mkQ s₀ ≠ 0 ∧
      ∃ (D : B.Transfers.{u,v,w,i,g,r,o,a}) (Y : D.OrderedCuts x.val s₀),
        let C := D.choice x.val s₀
        ∃ (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M)
          (A : ProductData (X.side C.pos hp) (X.side C.neg hn)),
          ProductRows Y ∧ Y.GridSpan ∧
          TableOrderedInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
            F B (X.packet x) w' (X.factors C hp hn A) ∧
          ECR2Statement ((X.packet x).full w') (D.E x.val s₀) ∧ lower ⟨_,hp⟩ ⟨_,hn⟩

end TablePackets

/-- The proper step with genericity on product packets, followed by descent
with principal transfer only at singleton packets. -/
def OrderedGenericStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M),
    let splits := TablePackets.OrderedFactors.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} X
    (∀ (x : M) (w' : WhittakerDatum F (X.packet x).G),
      x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
      splits x w' X.PairGeneric →
      UnitMultiplicity w'.U w'.χ (X.packet x).Q.π ∧ (X.packet x).GenericAt w') ∧
    ((∀ x : M, x.val.G.Tempered x.val.ψ → Fintype.card (X.packet x).Q.I = 1 →
        ∀ w', Subsingleton (X.packet x).G ∨
          ∃ D : B.Transfers.{u,v,w,i,g,r,o,a}, D.ECR1 x.val ∧
            PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,α,β,γ,δ,η,θ}
              B D x.val (X.packet x) w') →
      (∀ x : M, x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
        ∀ w', splits x w' (fun _ _ => True)) →
      ∀ x : M, x.val.G.Tempered x.val.ψ → ∀ w' : WhittakerDatum F (X.packet x).G,
        UnitMultiplicity w'.U w'.χ (X.packet x).Q.π ∧ (X.packet x).GenericAt w')

end Langlands.Endoscopy.Generic
