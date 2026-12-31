import Langlands.Endoscopy.MW.KStable
import Langlands.Endoscopy.MW.KTriplet

/-! # Stable conjugacy across strongly regular real components -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW

/-- The geometric and corrected (st1) relations agree across components when
either point is strongly regular. With regular target, every conjugator meets
the corrected Galois condition. -/
def KRegularStableStatement : Prop :=
  ∀ A : KTriplet, let K := A.space
    ∀ p q : K.points,
      ((K.StronglyRegular p ∨ K.StronglyRegular q) → (K.Stable p q ↔ K.Conjugate p q)) ∧
      (K.StronglyRegular q → ∀ y : K.Geo q.1,
        K.transfer q.1 p = twistedAction (K.θ q.1) y
          ((K.family.component q.1).G.constantPoint q.2 _) → y ∈ K.Y p q.1)

end Langlands.Endoscopy.MW
