import Langlands.Endoscopy.Weighted.CentralizerDescent
import Langlands.Endoscopy.Weighted.ChamberWeight

/-! # Polynomial continuation of the centralizer weight identity -/

noncomputable section
open Classical Module

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Differences of heights in the convention that the negative height is
positive orthogonal. Values away from the chambers are unrestricted. -/
def SignedHeight (R : Finset E) (a : Submodule ℝ E) (H : Finset E → a) : Prop :=
  ∃ U V : Finset E → a, IsPositiveOrthogonalSet R a (-U) ∧
    IsPositiveOrthogonalSet R a (-V) ∧ H = U - V

/-- Matched differences of heights on the ambient and centralizer arrangements. -/
def SignedUnder (R' R : Finset E) (b a : Submodule ℝ E)
    (H' : Finset E → b) (H : Finset E → a) : Prop :=
  ∃ (U' V' : Finset E → b) (U V : Finset E → a),
    IsPositiveOrthogonalSet R' b (-U') ∧ IsPositiveOrthogonalSet R' b (-V') ∧
    IsPositiveOrthogonalSet R a (-U) ∧ IsPositiveOrthogonalSet R a (-V) ∧
    HeightsUnder R' R b a U' U ∧ HeightsUnder R' R b a V' V ∧
    H' = U' - V' ∧ H = U - V

/-- Restricting the weight to an affine line gives a polynomial, including
at parameters where the heights do not give a positive orthogonal set. -/
def WeightLineStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (H K : Finset E → a), SignedHeight R a H → SignedHeight R a K →
      ∃ p : Polynomial ℂ, p.natDegree ≤ finrank ℝ (relativeSpace R a) ∧
        ∀ t : ℝ, IsFamily R a (heightFamily a (H + t • K)) ∧
          twistedWeight R a (H + t • K) = p.eval (t : ℂ)

/-- Descent through the same transverse section for a signed family. -/
def SignedDescentStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R' R : Finset E) (b a : Submodule ℝ E), IsRootSet R' → IsLeviSpace R' b →
    IsRootSet R → IsLeviSpace R a → b ≤ a → centralSpace R' ≤ centralSpace R →
    ∀ (H' : Finset E → b) (H : Finset E → a), SignedUnder R' R b a H' H →
    ∀ ξ : E, IsTransverseOffset R b a ξ →
      twistedWeight R' b H' = descentWeight R b (centralSpace R') a ξ H

def SignedProjectionStatement : Prop := WeightLineStatement.{u} ∧ SignedDescentStatement.{u}

end Langlands.Endoscopy.Weighted.ChamberWeight
