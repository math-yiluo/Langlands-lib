import Langlands.Endoscopy.Generic.TableOrdered
import Langlands.Endoscopy.Generic.OrderedChart

/-! # Normalized tensor tests on a packet chart -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open Tempered MeasureTheory Packet ECR ClassicalPacket Filter

universe u v w i g r o j b h z e a m p q k l d n s t y

universe i₀ i₁ i₂ o₀ o₁ o₂ d₀ d₁ d₂

/-- The distinguished value and orbital tests for the same function on
regular indices, with a single choice of pairings and measures. -/
def CalibratedTensorTests {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (dg : Measure G)
    {H L : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (ν : Measure H)
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] (ρ : Measure L)
    {Y Z N : Type}
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [MeasurableSpace Y] [MulAction G Y]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [TopologicalSpace Z] [IsModuleTopology F Z]
    [MeasurableSpace Z] [T2Space Z] [MulAction H Z]
    [AddCommGroup N] [Module F N] [FiniteDimensional F N] [TopologicalSpace N] [IsModuleTopology F N]
    [MeasurableSpace N] [T2Space N] [MulAction L N] [MulAction (H × L) (Z × N)]
    (u : OpenPartialHomeomorph Y G) (v : OpenPartialHomeomorph Z H)
    (w : OpenPartialHomeomorph N L) (matchTest : SchwartzBruhat G → SchwartzBruhat (H × L) → Prop)
    (dY : Measure Y) {α : LinearMap.BilinForm F Y} (hs : α.IsSymm) (hn : α.Nondegenerate)
    (dZ : Measure (Z × N)) {β : LinearMap.BilinForm F (Z × N)}
    (hs' : β.IsSymm) (hn' : β.Nondegenerate)
    {I : Type i₀} {J : Type i₁} {K : Type i₂} {O : Type o₀} {P : Type o₁} {Q : Type o₂}
    (A : CharacterGerm.{i₀,0,o₀,d₀} I Y O) (B : CharacterGerm.{i₁,0,o₁,d₁} J Z P)
    (C : CharacterGerm.{i₂,0,o₂,d₂} K N Q) (a₀ : O) : Prop :=
  ∃ (Δ : O → ℂ) (forms : WeilData ψ α β), forms.Kottwitz ∧
    Δ a₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1 ∧
    TensorTests.{g,h,i₀,i₁,i₂,o₀,o₁,o₂,d₀,d₁,d₂,y} (F := F) dg ν ρ u v w matchTest
      dY (isSelfDualBicharacter_pairingCharacter ψ hs hn)
      dZ (isSelfDualBicharacter_pairingCharacter ψ hs' hn') A B C a₀ Δ

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 7000 in
/-- On the split at a table place the calibrated chart tests give the
input for the ordered packet comparison. -/
def CalibratedChartStatement : Prop :=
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
    A.Orbital → GermModel.AtOrbit.{h,j,z,m,k,n} A r₀ w'.U w'.χ →
    (∀ x, GermModel.AtOrbit.{h,j,z,p,l,s} B x (plus x).U (plus x).χ) →
    (∀ x, GermModel.AtOrbit.{h,j,z,q,d,t} B' x (minus x).U (minus x).χ) →
    A.D.InvariantFiber (G := X.G) f₀ →
    B.D.InvariantFiber (G := D.pos.G) f → B'.D.InvariantFiber (G := D.neg.G) f' →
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
    TableOrderedInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} F P.B X w' D

end Langlands.Endoscopy.Generic
