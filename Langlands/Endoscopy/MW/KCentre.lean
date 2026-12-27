import Langlands.Endoscopy.MW.CentralTransport
import Langlands.Endoscopy.MW.KPinned
import Langlands.Endoscopy.SimultaneousTransfer.LeviFibers

/-! # The geometric twisted centre across components of a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

attribute [local instance] componentAffine componentFiniteType geometricAffine

namespace KSpace
variable (K : KSpace) (i j : K.family.Index)

/-- The twisted centre in the pinning of component `i`. -/
abbrev Centre (p : ComponentPin (K.family.component i)) :=
  CentralFibre.Centre p.toSplitPinning (geometricTwist (K.θ i))

/-- The comparison is induced by the frame with its given shift of origin,
using any inner correction aligning the two pinnings. -/
def CarriesCentre (p : ComponentPin (K.family.component i))
    (q : ComponentPin (K.family.component j)) (c : K.Centre j q → K.Centre i p) : Prop :=
  CentralFibre.Carries q.toSplitPinning p.toSplitPinning (geometricTwist (K.θ j))
    (geometricTwist (K.θ i)) (K.comparison i j) (K.shiftPoint i j) c

end KSpace

/-- The component identifications of the twisted centre are unique, unital
and transitive, also when changing the pinning of a fixed component. -/
def KCentreStatement : Prop :=
  ∀ (K : KSpace) (i j : K.family.Index)
    (p : ComponentPin (K.family.component i)) (q : ComponentPin (K.family.component j)),
    (∃! c : K.Centre j q ≃ K.Centre i p, K.CarriesCentre i j p q c) ∧
    K.CarriesCentre i i p p id ∧
    ∀ (l : K.family.Index) (r : ComponentPin (K.family.component l)),
      K.shiftPoint i l = rationalPoints.mapEquiv (K.comparison i j) (K.shiftPoint j l) *
        K.shiftPoint i j ∧
      ∀ (c : K.Centre j q → K.Centre i p) (d : K.Centre l r → K.Centre j q),
        K.CarriesCentre i j p q c → K.CarriesCentre j l q r d →
          K.CarriesCentre i l p r (c ∘ d)

end Langlands.Endoscopy.MW
