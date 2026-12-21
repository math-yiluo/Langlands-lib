import Langlands.Endoscopy.Classification.LocalAubertInvolution
import Langlands.Representation.Aubert.GeneralCorollaryTargets

/-! # Rank-one exchange on connected packet labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep Aubert.General
open SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical CategoryTheory.MonObj

universe u g r

/-- Identify the two named packet classes exchanged in a maximal cuspidal
induction using their sum in the exact Grothendieck group. -/
def InitialRationalExchangeStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (D : LocalGroup.RationalChart k) {L : LocalGroup.{g}}
    (e : D.X ≃ₜ* L.X) (hc : ∀ x, x ∈ L.identity) (π τ : L.Irr.{g,max (u+1) r})
    (J : Finset D.Roots), IsMaximalStandard J →
    let C := D.system.{u,r} (D.pointMeasure e)
    ∀ (σ : SmoothRep.{0,u,max (u+1) r} ℂ (C.M J)) (hi : σ.IsIrreducible),
      IsLeviCuspidal C.P C.M C.U C.closed J (C.hM J) (C.hL J) σ →
      ofRepresentation ((normalizedInductionFunctor (C.h J) (C.closed J)).obj σ)
        ((C.finite J).1 σ (hasFiniteLength_of_isIrreducible hi)) =
        D.pointClass e π + D.pointClass e τ →
      (D.atGroup e hc).dual π = τ ∧ (D.atGroup e hc).dual τ = π

end Langlands.Endoscopy.CoTempered
