import Langlands.Endoscopy.CoTempered.InitialComponentEuler
import Langlands.Endoscopy.CoTempered.InitialProductSum
import Langlands.Endoscopy.Classification.LocalIndexTwoAubert

/-! # Tensor comparison of assigned extensions via signed degrees -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted Aubert.General ComponentEuler
open MeasureTheory SmoothRep InitialProduct
open _root_.CategoryTheory
universe g r
attribute [local instance] LocalGroup.identityHaar_isHaarMeasure
set_option maxHeartbeats 1200000

/-- The character comparison and finite length inputs for an individual label. -/
def InitialComponentTensor.Input {L : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type g} [Fintype ι] [LinearOrder ι] (C : D.TerminalData ι)
    (M : L.AubertModels.{g,max g r}) (π : L.Irr.{g,max g r}) (Z : CenterRanks) : Prop :=
  (∃ m : ℕ, LabelTerms.{g,max g r,g} C M π m Z L.identityHaar) ∧
    ∀ s, (Complex.termObject.{g,g,max g r} C.P C.M C.U C.dec C.closed
      (restrictSubgroup L.identity.toSubgroup (L.model π)) s).HasFiniteLength

/-- If the signed homogeneous degrees of the full group factor off the same
irreducible tensor factor and the center characters match, the assigned dual
models factor too. -/
def InitialComponentTensorStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    {L H : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] [LocallyCompactSpace H.identity.toSubgroup]
    [NonarchimedeanGroup H.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} {E : IndexTwo H.identity.toSubgroup}
    {ι κ : Type g} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    (C : D.TerminalData ι) (R : E.TerminalData κ)
    (M : L.AubertModels.{g,max g r}) (N : H.AubertModels.{g,max g r})
    (π : L.Irr.{g,max g r}) (τ : H.Irr.{g,max g r}) (Z W : CenterRanks)
    (e : L.X ≃ₜ* (G × H.X)) (A : SmoothRep.{0,g,max g r} ℂ G),
    A.IsIrreducible → InitialComponentTensor.Input.{g,r} C M π Z →
    InitialComponentTensor.Input.{g,r} R N τ W →
    (∀ x : L.X, Z.correction D x = W.correction E (e x).2) →
    (∀ k, Nonempty (InitialComponent.term.{g,g,r} C π k ≅ tensor e A (InitialComponent.term.{g,g,r} R τ k))) →
    Nonempty (L.model (M.dual π) ≅ tensor e A (H.model (N.dual τ)))

end Langlands.Endoscopy.CoTempered
