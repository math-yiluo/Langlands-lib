import Langlands.Geometry.Perverse.WeilPointSections

/-! # Vanishing of morphisms from the unit over a finite field -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.Geometry.Perverse

attribute [local instance 1100] CategoryTheory.instOverClass

/-- With no Frobenius fixed vectors in degrees zero and minus one, maps
from the unit vanish in the derived category of Weil sheaves itself. -/
def WeilPointVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : WeilComplex k ℓ (Spec (.of k))),
    let H := WeilComplex.cohomologyFrobeniusModule (k₀ := k) (l := ℓ) K
    (∀ x, (H 0).frobenius x = x → x = 0) →
    (∀ x, (H (-1)).frobenius x = x → x = 0) →
    ∀ f : WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ (Spec (.of k))) ⟶ K, f = 0

end Langlands.Geometry.Perverse
