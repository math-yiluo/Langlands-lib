import Langlands.Stabilization.Geometric.Descent.StableConjugacy
import Langlands.Endoscopy.Weighted.LieOrbitFactor

/-! # Descent of geometric conjugation by rational adjoint lifts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme hiding geometricPoint
open Geometric.Descent
open TwistedElliptic (Gal Geom geometricPoint)
open Endoscopy.Weighted.LieOrbitFactor
set_option autoImplicit false
universe u

/-- Central Galois discrepancies characterize geometric conjugations that
descend to group scheme automorphisms, with the same conjugator acting on
geometric and rational classes. -/
def AdjointDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))),
  IsConnectedReductive G → ∀ t : Geom G,
    t ∈ adjointLifts (Gal F) (Geom G) ↔
    ∃! a : G ≅ G, (∀ b : Geom G, geomMap a.hom b = t * b * t⁻¹) ∧
      ∀ x : rationalPoints G, geometricPoint (rationalPoints.map a.hom x) =
        t * geometricPoint x * t⁻¹

end Langlands.Stabilization.Singular
