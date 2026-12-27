import Langlands.Endoscopy.Classification.SquareSelection

/-! # Nonnegative coefficients of a positive auxiliary distribution -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open scoped Classical ComplexOrder
universe g r o v

/-- Extract coefficients from positivity on products, allowing repeated
restricted characters at any or all of the places. -/
def AuxiliaryTraceWeightsStatement : Prop :=
  ∀ (V : Type v) [Fintype V] (H : V → LocalGroup.{g})
    [∀ v, (H v).haar.Regular] [∀ v, (H v).haar.IsMulRightInvariant],
    (∀ v, (H v).identity.toSubgroup.index = 1 ∨ (H v).identity.toSubgroup.index = 2) →
    ∀ (J : Type o) [Fintype J] (π : ∀ v, J → (H v).Irr.{g,r}) (w : J → ℂ),
    (∀ t : ∀ v, (H v).IdentityTest, (∀ v, (H v).IsIdentitySquare (t v)) →
      0 ≤ ∑ i, w i * ∏ v, (H v).theta (π v i) (t v).val) →
    ∀ j, 0 ≤ ∑ i, if ∀ v, (H v).SameRestriction (π v i) (π v j) then w i else 0

end Langlands.Endoscopy.Classification
