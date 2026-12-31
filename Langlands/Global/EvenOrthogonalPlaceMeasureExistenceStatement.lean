import Langlands.Global.EvenOrthogonalPlaceIntertwining

/-!
# Compatible measures for the even special orthogonal intertwining integral

The measure assertion underlying Arthur, *The endoscopic classification
of representations*, §2.3, pp. 82 and 85, with one finite place separated.
-/

noncomputable section

universe u

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Global _root_.Langlands.Endoscopy
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord)

/-- Existence of a compatible pair of measures with prescribed normalization
at all finite places. At `u` use `U` and elsewhere use the components of
one global additive character. -/
def EvenOrthogonalPlaceMeasureExistenceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (m : ℕ) (d : Kˣ)
    (c : EvenOrthogonal.Cuts m) (e e' : Coord m → ℤ)
    (he : IsChamberWeight K m d True c e) (he' : IsChamberWeight K m d True c e')
    (u : FinitePlace K) (U : FinitePlaceData d u) (b : Kˣ)
    (A : ∀ v : FinitePlace K, FinitePlaceData d v),
    (∀ v : FinitePlace K, v ≠ u → (A v).IsComponent b) →
    ∃ (mu_inf : @Measure (AwayQuotient K m d e e' (archimedeanSubgroup K m d)) (borel _))
      (mu_fin : @Measure (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) (borel _)),
      IsPinnedAwayMeasure u A he he' mu_fin ∧
        IsFubiniCompatible u U he he' mu_inf mu_fin

end Langlands.Global.EvenOrthogonalGroupScheme
