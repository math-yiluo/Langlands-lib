import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

/-! # Ambient strong regularity on geometric classes of semisimple points -/

open CategoryTheory Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

/-- After applying a group morphism, strongly regular image is a property
of the geometric conjugacy class of a semisimple point. -/
def GeometricRegularTransportStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (M G : Component K) (j : M.G ⟶ G.G)
    (x y : M.points), M.Semisimple x → M.Semisimple y →
    geometricConjugate (Iso.refl M.G) x y →
    (G.StronglyRegular (rationalPoints.map j x) ↔ G.StronglyRegular (rationalPoints.map j y))

end Langlands.Stabilization.Ordinary.Local
