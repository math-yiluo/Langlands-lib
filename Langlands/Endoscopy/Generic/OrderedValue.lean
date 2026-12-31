import Langlands.Endoscopy.Generic.TableOrdered

/-! # A single split and the generic member of each factor -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p q k l d n s t y

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace TablePackets
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {M : Set (Key K)}
  (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)

/-- Existence and uniqueness on a smaller tempered packet, with no condition on its pairing. -/
def LowerUnique (x y : M) : Prop :=
  B.C.dimension (B.P y.val).blocks < B.C.dimension (B.P x.val).blocks →
    y.val.G.Tempered y.val.ψ → ∀ w' : WhittakerDatum F (X.packet y).G,
      ∃! i, Nontrivial (functionals w'.U w'.χ ((X.packet y).Q.π i))

/-- The coefficient equation at each connected lift of this sign. -/
def SplitValue (x : M) (w' : WhittakerDatum F (X.packet x).G) (s₀ : A (B.P x.val).I) : Prop :=
  let Z := X.packet x
  ∀ c : Multiplicative (Z.labels w').B,
    (B.P x.val).family.centralRelations.mkQ s₀ = (Z.labels w').q c.toAdd →
    ∑ i, indicator (Nontrivial (functionals w'.U w'.χ (Z.Q.π i))) *
      (Z.d w').value i (Z.equiv w' c) = 1

/-- One realization of the tensor product and its ordered tests at a given sign. -/
def OrderedWitness (x : M) (w' : WhittakerDatum F (X.packet x).G) (s₀ : A (B.P x.val).I) : Prop :=
  ∃ (T : Transfer.{u,v,w,g,max g (r+1),a} B.S) (C : B.Choice T x.val s₀)
    (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M) (A : ProductData (X.side C.pos hp) (X.side C.neg hn)),
    X.LowerUnique x ⟨_,hp⟩ ∧ X.LowerUnique x ⟨_,hn⟩ ∧
    ProductECR B ((X.packet x).full w') (B.endoscopic C) ∧
    TableOrderedInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
      F B (X.packet x) w' (X.factors C hp hn A)

end TablePackets

/-- From one witness to its coefficient equation, and from enough witnesses
for the nonidentity components to the full generic pairing. -/
def OrderedValueStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)
    (x : M) (w' : WhittakerDatum F (X.packet x).G),
    x.val.G.Tempered x.val.ψ →
    let W₀ := TablePackets.OrderedWitness.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} X x w'
    (∀ s₀ : A (B.P x.val).I, ConnectedSign (B.P x.val) s₀ →
      (B.P x.val).family.centralRelations.mkQ s₀ ≠ 0 → W₀ s₀ →
      (X.packet x).AtMostOne w' ∧ X.SplitValue x w' s₀) ∧
    (1 < Fintype.card (X.packet x).Q.I →
      (∀ c : Multiplicative ((X.packet x).labels w').B, c ≠ 1 →
        ∃ s₀ : A (B.P x.val).I, ConnectedSign (B.P x.val) s₀ ∧
          (B.P x.val).family.centralRelations.mkQ s₀ = ((X.packet x).labels w').q c.toAdd ∧
          (B.P x.val).family.centralRelations.mkQ s₀ ≠ 0 ∧ W₀ s₀) →
      (X.packet x).AtMostOne w' ∧ (X.packet x).GenericAt w')

end Langlands.Endoscopy.Generic
