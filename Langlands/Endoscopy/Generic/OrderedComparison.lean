import Langlands.Endoscopy.Generic.ProjectedMatching
import Langlands.Endoscopy.Generic.TensorTransfer
import Langlands.Endoscopy.Tempered.OrderedCriterionStatement

/-! # Connected packet comparison from ordered orbital tests -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Packet ECR ClassicalPacket Filter

universe u v w i g r o j b h z e a m p q k l d n s t y y'

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 6500 in
/-- Ordered tensor tests and covariance of the group orbital sums suffice
for the averaged comparison at a fixed split. -/
def OrderedComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P) (w' : WhittakerDatum F X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀)
    [NonarchimedeanGroup X.G] [NonarchimedeanGroup (D.pos.G × D.neg.G)]
    [X.μ.IsMulRightInvariant] [D.pos.μ.IsMulRightInvariant] [D.neg.μ.IsMulRightInvariant]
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
    {b₀ b₁ b₂ : ℕ} (f₀ : A.Y → Fin b₀ → F) (f : B.Y → Fin b₁ → F) (f' : B'.Y → Fin b₂ → F)
    (r₀ : O) (forms : WeilData ψ A.β T.model.β) (Δ : O → ℂ),
    letI := t2Space_of_finiteDimensional F B.Y
    letI := t2Space_of_finiteDimensional F B'.Y
    letI : MulAction (D.pos.G × D.neg.G) (B.Y × B'.Y) := T.model.act
    let M := fun f g => D.transfer.matching _ _ _ D.xi (U.lift f).val (productTest D V N g)
    A.Orbital → GermModel.AtOrbit.{h,j,z,m,k,n} A r₀ w'.U w'.χ →
    (∀ x, GermModel.AtOrbit.{h,j,z,p,l,s} B x (plus x).U (plus x).χ) →
    (∀ y, GermModel.AtOrbit.{h,j,z,q,d,t} B' y (minus y).U (minus y).χ) →
    A.D.InvariantFiber (G := X.G) f₀ →
    B.D.InvariantFiber (G := D.pos.G) f → B'.D.InvariantFiber (G := D.neg.G) f' →
    A.Symmetry U.c → B.Symmetry V.c → B'.Symmetry N.c →
    forms.Kottwitz → Δ r₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1 →
    ProjectedRows.{h,h,y} X.μ (D.pos.μ.prod D.neg.μ) U.c V.c N.c M →
    TensorTests.{h,h,j,j,j,m,p,q,k,l,d,y'} (F := F) X.μ D.pos.μ D.neg.μ
      A.e B.e B'.e M A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
      T.d.measure (isSelfDualBicharacter_pairingCharacter ψ T.symm T.nondeg) A.D B.D B'.D r₀ Δ →
    Nonempty (Comparison.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,max p q,k,max l d p q} X w' D)

end Langlands.Endoscopy.Generic
