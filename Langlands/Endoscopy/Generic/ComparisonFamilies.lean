import Langlands.Endoscopy.Generic.TableOrdered

/-! # The two Whittaker families in an ordered comparison -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open Tempered MeasureTheory Packet ECR ClassicalPacket Filter

universe u v w i g r o j b h z e a m p q k l d n s t y

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 7000 in
/-- Construct the comparison with regular indices the pairs of factor
indices, preserving both specified families of Whittaker data. -/
def ComparisonFamiliesStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B₀ : PacketTable.{u,v,w,i,g,r,o} K) {P : ECR.Parameter.{u,v,w,i} B₀.C}
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B₀.S P)
    (w' : WhittakerDatum F X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a} F B₀.S (P := P) s₀)
    (H : TableChart B₀ X w') (J : TableChart B₀ D.pos D.pos.w₀)
    (L : TableChart B₀ D.neg D.neg.w₀)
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
    (r₀ : O) (forms : WeilData ψ A.β T.model.β) (Δ : O → ℂ),
    (B₀.C.kind P.group ≠ .evenO → H.c = .refl _) →
    (B₀.C.kind D.split.pos.param.group ≠ .evenO → J.c = .refl _) →
    (B₀.C.kind D.split.neg.param.group ≠ .evenO → L.c = .refl _) →
    A.Orbital → GermModel.AtOrbit.{h,j,z,m,k,n} A r₀ w'.U w'.χ →
    (∀ x, GermModel.AtOrbit.{h,j,z,p,l,s} B x (plus x).U (plus x).χ) →
    (∀ x, GermModel.AtOrbit.{h,j,z,q,d,t} B' x (minus x).U (minus x).χ) →
    A.D.InvariantFiber (G := X.G) f₀ →
    B.D.InvariantFiber (G := D.pos.G) f → B'.D.InvariantFiber (G := D.neg.G) f' →
    A.Symmetry H.c → B.Symmetry J.c → B'.Symmetry L.c →
    forms.Kottwitz → Δ r₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1 →
    (∀ U V N, H.Realizes U → J.Realizes V → L.Realizes N →
      letI := t2Space_of_finiteDimensional F B.Y
      letI := t2Space_of_finiteDimensional F B'.Y
      letI : MulAction (D.pos.G × D.neg.G) (B.Y × B'.Y) := T.model.act
      TensorTests.{h,h,j,j,j,m,p,q,k,l,d,y} (F := F) X.μ D.pos.μ D.neg.μ A.e B.e B'.e
        (fun x z => D.transfer.matching _ _ _ D.xi (U.lift x).val (productTest D V N z))
        A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
        T.d.measure (isSelfDualBicharacter_pairingCharacter ψ T.symm T.nondeg) A.D B.D B'.D r₀ Δ) →
    ∃ (C : Comparison.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,max p q,k,max l d p q} X w' D)
      (e : C.R ≃ R × R'), ∀ r, C.plus r = plus (e r).1 ∧ C.minus r = minus (e r).2

end Langlands.Endoscopy.Generic
