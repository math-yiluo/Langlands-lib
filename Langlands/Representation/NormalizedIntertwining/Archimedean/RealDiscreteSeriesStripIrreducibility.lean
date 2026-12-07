import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor

/-!
# Ordered real discrete series induction in the open unit strip

The determinant twists of real discrete series blocks give an irreducible induced
Harish-Chandra module when their real parts are in Langlands order and every pairwise
real difference has absolute value less than one.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Irreducibility of the ordered real discrete series induction in the open unit strip. -/
def RealDiscreteSeriesStripIrreducibilityStatement : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (δ : Blocks ℝ B),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧
      ∃ t : ℝ, IsDiscreteSeriesBlock realParameterSystem (δ i) t) →
    ∀ (s : Fin B.length → ℂ), Antitone (fun i => (s i).re) →
      (∀ i j, |(s i - s j).re| < 1) →
      IsIrreducibleGKModule (inducedRep δ s) (inducedLie δ s)

end Langlands.NormalizedIntertwining.Archimedean
