import Langlands.Endoscopy.Weighted.PairedTransfer
import Langlands.Endoscopy.Weighted.InducedPairs

/-! # Simultaneous transfer in the two elliptic expansions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection

universe u v w t r s
universe vA wA iA jA kA sA tA vB wB iB jB kB sB tB
universe vC wC iC jC kC sC tC vD wD iD jD kD sD tD

/-- Transfer to the characteristic-zero induced pairs at all the common
indices. The first conclusion supplies the input for `InducedPairsStatement`.
The second applies that descent comparison to the transferred values. -/
def InducedTransferStatement : Prop :=
  ∀ {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
    {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype Λ]
    (X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ)
    [Fintype X.twisted.inducedElliptic] [∀ L, Fintype (X.barred L).inducedElliptic]
    [∀ q, Fintype (X.Epsilon q)] [Fintype X.Common]
    (C : EllipticCenterGeometry D K B Γ X),
    LeviCentralizerSpaces X C.a →
    ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] (π : UnramifiedQuotient F Γ)
      (I : ∀ x : X.Common, InducedPair C π x)
      {k : Type r} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
      {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] {π' : UnramifiedQuotient L Γ}
      (P : LabelField π₀ π') (Q : LabelField π₀ π)
      (U : ∀ x, PairedLieEvaluation.{s,0,vA,wA,iA,jA,kA,sA,tA,vB,wB,iB,jB,kB,sB,tB} (I x).M π')
      (V : ∀ x, PairedLieEvaluation.{t,0,vC,wC,iC,jC,kC,sC,tC,vD,wD,iD,jD,kD,sD,tD} (I x).M π),
      Finset.univ.sup (fun x => pairedPrimeBound (I x).ψ) < ringChar k →
      (∀ x, PairedLieEvaluation.OrdinaryComparison P Q (U x) (V x)) →
      (∀ x, (V x).Supported) → (∀ x, (U x).IntegralIdentity) →
      (∀ x, (V x).j = (I x).j ∧
        PairedRegularIdentity (I x).M π (I x).j (V x).S (V x).T) ∧
      (InducedPairsStatement.{u,v,w,t} →
        ∀ (sI : ∀ L, (X.barred L).inducedElliptic → ℂ)
          (sJ : ∀ q : X.twisted.inducedElliptic, X.Epsilon q.val → ℂ),
          (∀ x, sI (X.eI x).1 (X.eI x).2.val = (V x).T (I x).b₂) →
          (∀ x, sJ (X.eJ x).1 (X.eJ x).2.val = (V x).S (I x).b₁) →
          (∀ x, (I x).j (I x).b₁ = (I x).b₂) ∧
          (∃ R : X.Common → FixedCenterDiagram (DualTorus D) (DualTorus B),
            ∀ x, C.Realizes x (R x) ∧ (I x).CorrectedRatio (R x) ∧
              ((R x).cI (X.dI x.val.2) : ℂ) * sI (X.eI x).1 (X.eI x).2.val =
              ((R x).cJ (X.dI x.val.2) : ℂ) * sJ (X.eJ x).1 (X.eJ x).2.val) ∧
          barredDescentSum X.barred X.dI sI =
            epsilonDescentSum X.twisted X.Epsilon X.dJ C.Z sJ)

end Langlands.Endoscopy.Weighted
