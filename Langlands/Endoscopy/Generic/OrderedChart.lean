import Langlands.Endoscopy.Tempered.OrderedCriterionStatement
import Langlands.Endoscopy.Generic.TableInduction
import Langlands.Endoscopy.Tempered.PacketOrbitsStatement

/-! # Ordered tests in the coordinates of the packet table -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open Tempered MeasureTheory Packet ECR ClassicalPacket Filter

universe u v w i g r o a j b h z e m p q k l d y

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 7000 in
/-- The matching equation of the packet table in the three connected
charts, and transport of its ordered orbital tests to the source model. -/
def OrderedChartStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : TablePlace.{u,v,w,i,g,r,o,a})
    {S : Set (Key P.K)} (Y : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F P.B S) (hx : P.x ∈ S),
    let X := Y.packet ⟨P.x,hx⟩
    let C := P.D.choice P.x (P.p.component P.z)
    ∀ (w' : WhittakerDatum F X.G) (hp : C.pos.key ∈ S) (hn : C.neg.key ∈ S)
      (prod : ProductData (Y.side C.pos hp) (Y.side C.neg hn)),
    let D := Y.factors C hp hn prod
    ∀ (H : TableChart P.B X w') (J : TableChart P.B D.pos D.pos.w₀)
      (L : TableChart P.B D.neg D.neg.w₀) (U : Coordinates X w')
      (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀),
    H.Realizes U → J.Realizes V → L.Realizes N →
    let M := fun f s => D.transfer.matching _ _ _ D.xi (U.lift f).val (productTest D V N s)
    let rel := P.chartMatches (TablePlace.factorChart P.positiveGroup P.negativeGroup J.β L.β)
    (∀ f s, M f s ↔ rel (Hecke.TestFunction.pullback H.β.symm.toHomeomorph f) s) ∧
    ∀ (ψ : UnitaryAdditiveCharacter F)
      {O : Type m} {R : Type p} {R' : Type q} [Fintype O] [Fintype R] [Fintype R']
      (A : GermModel.{h,j,z,m,k} ψ X.μ X.Q.characters O)
      (B : GermModel.{h,j,z,p,l} ψ D.pos.μ D.pos.Q.characters R)
      (B' : GermModel.{h,j,z,q,d} ψ D.neg.μ D.neg.Q.characters R')
      (T : TensorExpansion D.tensor.adm D.tensor.irr B B')
      (r₀ : O) (Δ : O → ℂ) [MulAction P.H A.Y] (u' : OpenPartialHomeomorph A.Y P.H),
    letI := t2Space_of_finiteDimensional F B.Y
    letI := t2Space_of_finiteDimensional F B'.Y
    letI : MulAction (D.pos.G × D.neg.G) (B.Y × B'.Y) := T.model.act
    (∀ g x, H.β g • x = g • (x : A.Y)) → u'.source = A.e.source →
    (∀ x ∈ u'.source, u' x = H.β (A.e x)) →
    TensorTests.{g,h,j,j,j,m,p,q,k,l,d,y} (F := F) P.haar D.pos.μ D.neg.μ
      u' B.e B'.e rel A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
      T.d.measure (isSelfDualBicharacter_pairingCharacter ψ T.symm T.nondeg) A.D B.D B'.D r₀ Δ →
    TensorTests.{h,h,j,j,j,m,p,q,k,l,d,y} (F := F) X.μ D.pos.μ D.neg.μ
      A.e B.e B'.e M A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
      T.d.measure (isSelfDualBicharacter_pairingCharacter ψ T.symm T.nondeg) A.D B.D B'.D r₀ Δ

end Langlands.Endoscopy.Generic
