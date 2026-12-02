import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Resolution of a proper model of a smooth curve over a discrete valuation ring -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A proper flat model of a smooth proper geometrically connected curve over a discrete
valuation ring has a regular proper model dominating it by a map of models. This is the
proper-model case of Stacks Project, *Semistable Reduction*, Lemma 8.3 (tag 0C2U). -/
def CurveModelResolutionStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C X : Scheme.{u}) (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
    IsSmoothProperCurve c → IsProper x → Flat x → IsPullback i c x (Spec.algebraMap R K) →
      ∃ (Y : Scheme.{u}) (r : Y ⟶ X) (j : C ⟶ Y),
        IsProper r ∧ IsRegularProperModel c (r ≫ x) j ∧ j ≫ r = i

end Langlands.AbelianScheme
