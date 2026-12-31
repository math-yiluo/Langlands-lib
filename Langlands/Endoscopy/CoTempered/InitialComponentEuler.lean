import Langlands.Endoscopy.CoTempered.InitialComponentExchange
import Langlands.Endoscopy.CoTempered.ComponentSingle

/-! # Euler class of the signed index-two complex -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted Aubert.General ComponentEuler
open MeasureTheory SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
universe i g r
set_option maxHeartbeats 1200000

/-- The alternating sum of the full homogeneous degrees through any bound at least
as large as the terminal degree recovers the center-corrected class with its degree sign. -/
def InitialComponentEulerStatement : Prop :=
  ∀ {L : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type i} [Fintype ι] [LinearOrder ι] (C : D.TerminalData ι)
    (M : L.AubertModels.{g,max i g r}) (π : L.Irr.{g,max i g r}) (m : ℕ)
    (Z : CenterRanks) (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
    (ho : IsOpen ((Z.correction D).ker : Set L.X)),
    LabelTerms.{g,max i r,i} C M π m Z μ →
    (∀ s, (Complex.termObject.{i,g,max i r} C.P C.M C.U C.dec C.closed
      (restrictSubgroup L.identity.toSubgroup (L.model π)) s).HasFiniteLength) →
    ∃ (hl : ∀ k, (InitialComponent.term.{i,g,r} C π k).HasFiniteLength)
      (hx : (SmoothRep.twist (Z.correction D) ho (M.sharp π)).HasFiniteLength),
    ∀ n : ℕ, m ≤ n →
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k • ofRepresentation (InitialComponent.term.{i,g,r} C π k) (hl k) =
        (-1 : ℤ) ^ m • ofRepresentation (SmoothRep.twist (Z.correction D) ho (M.sharp π)) hx

end Langlands.Endoscopy.CoTempered
