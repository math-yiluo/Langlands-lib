import Langlands.Stabilization.Geometric.KGroupCentre

/-! # Weak approximation in the local product of a unipotent group -/

open AlgebraicGeometry Langlands.GroupScheme Langlands.Global

universe u

namespace Langlands.Stabilization.Geometric

/-- Simultaneous approximation at a finite set of places in the topology
of evaluation of regular functions. -/
def UnipotentWeakApproximationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (V : Finset (Place F))
    (U : GroupScheme (Spec (CommRingCat.of F))) [IsAffine U.X.left] [Smooth U.X.hom],
    ConnectedSpace U.X.left → IsUnipotent U →
    letI (v : ↥V) : TopologicalSpace (U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
      U.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v.val))
    DenseRange (fun (x : rationalPoints U) (v : V) =>
      GaloisPoint.extend F (AtPlace F v.val) U (GaloisPointComparison.rationalCoeffEquiv F U x))

end Langlands.Stabilization.Geometric
