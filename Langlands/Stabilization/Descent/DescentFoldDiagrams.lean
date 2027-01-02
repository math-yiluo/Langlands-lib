import Langlands.Stabilization.Descent.DescentChildSystems
import Langlands.Stabilization.Descent.DescentActiveCover

/-! # Constructing the two downstairs pinning diagrams -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme TwistedElliptic GeometricRoot StableParameters EndoscopicTorus
open DescentRefinement DescentGeometry Endoscopy.Weighted Nonstandard

universe u

namespace DescentGeometry.Site

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}
  {K : E.Torus} {p : Pair E.C} {y : K.Triple p} (D : Site K p y)

def leftPairs : Pairs D.S.Usc := OrbitRoot.prePair '' D.fold.left

/-- For the first endoscopic group use the entire active coroot lattice.
For the second centralizer keep the entire quotient torus. -/
structure Diagrams (Z : D.Direction) where
  H : Pinned F
  J : Pinned F
  C : Fold.Diagram D.S H J
  reads : D.Reads C
  height : C.height = Z.height
  left : Fold.Coordinates D.leftPairs (ParticularAdjoint.Lattice D.fold.m) C.first
  right : Fold.Coordinates D.rightPairs ⊤ C.second
  first : ∀ σ y, (left.torus (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F)
    H.pin.torus σ y)).val = D.U.fixed σ (left.torus y).val
  second : ∀ σ y, (right.torus (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F)
    J.pin.torus σ y)).val = Z.action σ (right.torus y).val

end DescentGeometry.Site

/-- Simultaneous pinning from the chamber of the second system and the
active system. The first sign test and its stability are conclusions. -/
def DescentFoldDiagramsStatement : Prop :=
  DescentActiveCoverStatement → DescentAmbientActionStatement → DescentBasedCoversStatement →
  DescentPinnedSystemStatement → DescentRootFoldingStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}
    {K : E.Torus} {p : Pair E.C} {y : K.Triple p} (D : Site K p y) (Z : D.Direction),
    Fold.Invariant D.leftPairs (ParticularAdjoint.Lattice D.fold.m) D.U.fixed ∧
    Fold.PreservesSigns D.leftPairs D.U.fixed (Z.height.comp (Fold.project D.S)) ∧
    Nonempty (D.Diagrams Z)

end Langlands.Stabilization.Descent
