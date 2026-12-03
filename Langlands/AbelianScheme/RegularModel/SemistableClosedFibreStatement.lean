import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Langlands.AbelianScheme.SemistableCurve
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Semistability of a model from its geometric closed fibre -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- In a regular proper model of a smooth proper geometrically connected curve over a
discrete valuation ring, semistability is equivalent to the fibre conditions at the
geometric closed point. -/
def RegularModelSemistableClosedFibreStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
    IsSmoothProperCurve c → IsRegularProperModel c x i →
      (IsSemistableCurve x ↔
        IsSemistableCurveOverField
          (pullback.snd x (geometricPointAt (Spec (.of R)) (IsLocalRing.closedPoint R))))

end Langlands.AbelianScheme
