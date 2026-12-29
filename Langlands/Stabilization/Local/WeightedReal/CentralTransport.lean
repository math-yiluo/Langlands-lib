import Langlands.Stabilization.Local.WeightedReal.OrbitalCentralTransform

/-! # Transport of a compact set by the real centre modulo the derived group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Compact transport for closed subgroups of the centre, and on the points of a
closed central group scheme before passing to the image subgroup. -/
def CentralTransportStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (d : H ⟶ G), IsConnectedReductive G →
    IsDerivedSubgroup d →
    let N := (rationalPoints.map d).range
    (∀ C : Subgroup (centralPoints G), IsClosed (C : Set (centralPoints G)) →
      CompactCentralTransport N C) ∧
    ∀ (Z : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine Z.X.left]
      [LocallyOfFiniteType Z.X.hom] (i : Z ⟶ G), IsClosedSubgroup i → IsCentral i →
      CompactCentralTransport N ((rationalPoints.map i).range.comap (centralPoints G).subtype) ∧
      ∀ K : Set (rationalPoints G), IsCompact K →
        IsCompact {z : rationalPoints Z | ∃ n ∈ N, rationalPoints.map i z * n ∈ K}

#check CentralTransportStatement

end Langlands.Stabilization.Local.WeightedReal
