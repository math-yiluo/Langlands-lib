import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Relative minimality from a supplied regular proper model -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Every regular proper model of a smooth proper geometrically connected curve over a
discrete valuation ring admits a morphism to a relatively minimal regular proper model. -/
def MinimalRegularModelOfRegularModelStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C X : Scheme.{u}) (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
    IsSmoothProperCurve c → IsRegularProperModel c x i →
    ∃ (Y : Scheme.{u}) (y : Y ⟶ Spec (.of R)) (j : C ⟶ Y),
      IsMinimalRegularModel c y j ∧ ∃ f : X ⟶ Y, f ≫ y = x ∧ i ≫ f = j

end Langlands.AbelianScheme
