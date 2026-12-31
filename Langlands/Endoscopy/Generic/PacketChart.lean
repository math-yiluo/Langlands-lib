import Langlands.Endoscopy.Generic.CalibratedChart
import Langlands.Endoscopy.Generic.PacketOrbit
import Langlands.Endoscopy.Generic.OrderedValue

/-! # A packet chart with geometric Whittaker inputs -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open Tempered MeasureTheory Packet ECR ClassicalPacket Filter

universe u v w i g r o j b h z e a m p q k l d n s t y l₀ l₁ l₂

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 7000 in
/-- From Whittaker sources and the three orbit fibres to an ordered witness
and the connected coefficient at the sign of the table place. -/
def PacketChartStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : TablePlace.{u,v,w,i,g,r,o,a})
    {S : Set (Key P.K)} (Y : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F P.B S) (hx : P.x ∈ S),
    let X := Y.packet ⟨P.x,hx⟩
    let C := P.D.choice P.x (P.p.component P.z)
    ∀ (w' : WhittakerDatum F X.G) (hp : C.pos.key ∈ S) (hn : C.neg.key ∈ S)
      (prod : ProductData (Y.side C.pos hp) (Y.side C.neg hn)),
    let D := Y.factors C hp hn prod
    ∀ (H : TableChart P.B X w') (J : TableChart P.B D.pos D.pos.w₀)
      (L : TableChart P.B D.neg D.neg.w₀)
      [NonarchimedeanGroup X.G] [NonarchimedeanGroup (D.pos.G × D.neg.G)]
      (ψ : UnitaryAdditiveCharacter F)
      {O : Type m} {R : Type p} {R' : Type q} [Fintype O] [Fintype R] [Fintype R']
    (plus : R → WhittakerDatum F D.pos.G) (minus : R' → WhittakerDatum F D.neg.G)
    (A : GermModel.{h,j,z,m,k} ψ X.μ X.Q.characters O)
    (B : GermModel.{h,j,z,p,l} ψ D.pos.μ D.pos.Q.characters R)
    (B' : GermModel.{h,j,z,q,d} ψ D.neg.μ D.neg.Q.characters R')
    (T : TensorExpansion D.tensor.adm D.tensor.irr B B')
    [ContinuousSMul X.G A.Y] [SMulCommClass X.G F A.Y]
    [ContinuousSMul D.pos.G B.Y] [ContinuousSMul D.neg.G B'.Y]
    [SMulCommClass D.pos.G F B.Y] [SMulCommClass D.neg.G F B'.Y]
    (b₀ b₁ b₂ : ℕ) (f₀ : A.Y → Fin b₀ → F) (f : B.Y → Fin b₁ → F) (f' : B'.Y → Fin b₂ → F)
    (r₀ : O) [MulAction P.H A.Y] (u' : OpenPartialHomeomorph A.Y P.H),
    (P.B.C.kind (P.B.P P.x).group ≠ .evenO → H.c = .refl _) →
    (P.B.C.kind D.split.pos.param.group ≠ .evenO → J.c = .refl _) →
    (P.B.C.kind D.split.neg.param.group ≠ .evenO → L.c = .refl _) →
    A.OrbitFiber f₀ → B.OrbitFiber f → B'.OrbitFiber f' →
    WhittakerLattices.{h,0,0,n} X.μ w'.U w'.χ ψ A.symm A.nondeg A.dY A.e
      (A.x r₀) (A.D.regular r₀) A.D.dim →
    (∀ i, WhittakerSource.{h,z,l₀} X.μ w'.U w'.χ (X.Q.π i)) →
    (∀ x, WhittakerLattices.{h,0,0,s} D.pos.μ (plus x).U (plus x).χ ψ B.symm B.nondeg B.dY B.e
      (B.x x) (B.D.regular x) B.D.dim) →
    (∀ x i, WhittakerSource.{h,z,l₁} D.pos.μ (plus x).U (plus x).χ (D.pos.Q.π i)) →
    (∀ x, WhittakerLattices.{h,0,0,t} D.neg.μ (minus x).U (minus x).χ ψ B'.symm B'.nondeg B'.dY B'.e
      (B'.x x) (B'.D.regular x) B'.D.dim) →
    (∀ x i, WhittakerSource.{h,z,l₂} D.neg.μ (minus x).U (minus x).χ (D.neg.Q.π i)) →
    A.Symmetry H.c → B.Symmetry J.c → B'.Symmetry L.c →
    (∀ g x, H.β g • x = g • (x : A.Y)) → A.e.source = u'.source →
    (∀ x ∈ A.e.source, u' x = H.β (A.e x)) →
    letI := t2Space_of_finiteDimensional F B.Y
    letI := t2Space_of_finiteDimensional F B'.Y
    letI : MulAction (D.pos.G × D.neg.G) (B.Y × B'.Y) := T.model.act
    CalibratedTensorTests.{g,h,y,j,j,j,m,p,q,k,l,d} ψ P.haar D.pos.μ D.neg.μ u' B.e B'.e
      (P.chartMatches (TablePlace.factorChart P.positiveGroup P.negativeGroup J.β L.β))
      A.dY.measure A.symm A.nondeg (B.dY.measure.prod B'.dY.measure) T.symm T.nondeg
      A.D B.D B'.D r₀ →
    TableOrderedInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} F P.B X w' D ∧
    X.AtMostOne w' ∧
    (ProductECR P.B (X.full w') P.pair →
      Y.LowerUnique ⟨P.x,hx⟩ ⟨_,hp⟩ → Y.LowerUnique ⟨P.x,hx⟩ ⟨_,hn⟩ →
      let s₀ := P.p.component P.z
      TablePackets.OrderedWitness.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
        Y ⟨P.x,hx⟩ w' s₀ ∧
      (P.x.G.Tempered P.x.ψ → ConnectedSign (P.B.P P.x) s₀ →
        (P.B.P P.x).family.centralRelations.mkQ s₀ ≠ 0 → Y.SplitValue ⟨P.x,hx⟩ w' s₀))

end Langlands.Endoscopy.Generic
