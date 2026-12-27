import Langlands.Endoscopy.GeometricTransfer.KOrbital
import Langlands.Endoscopy.MW.Parabolic

/-! # Detection on a real twisted Levi by ambient strongly regular orbits -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer

attribute [local instance] KOrbital.Component.norm KOrbital.Component.normedSpace

/-- Vanishing on the strongly regular locus of the ambient group detects
the zero class in the invariant quotient of a real twisted Levi. -/
def RealLeviRegularDetectionStatement : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of ℝ))) (α : G ≅ G) (L : MW.LeviSpace α),
    FiniteGeometricOuterOrder α → FiniteGeometricOuterOrder L.origin.actM →
    ∀ (c : KOrbital.Component L.origin.actM) [FiniteDimensional ℝ c.V]
      (f : c.orbital.Q),
      (∀ p : Regular L.origin.actM,
        Nonempty (RegularModel α (rationalPoints.map L.m p.val * L.origin.z)) →
        c.orbital.tests.eval p f = 0) → f = 0

end Langlands.Endoscopy.GeometricTransfer
