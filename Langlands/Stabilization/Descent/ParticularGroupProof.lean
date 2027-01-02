import Langlands.Stabilization.Descent.ParticularGroup
import Langlands.GroupScheme.SimplyConnected.WeilRestriction
import Langlands.GroupScheme.Rational.InfiniteFieldCenterComparisonProof
import Langlands.GroupScheme.Rational.FiniteQuotientCompactness

/-! # Simple connectedness and finite geometric centre of a particular group -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Over an infinite field, the abstract centre of the rational points of a
semisimple group is finite. -/
theorem IsSemisimple.finite_center_rationalPoints {k : Type*} [Field k] [Infinite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsSemisimple G) :
    Finite (Subgroup.center (rationalPoints G)) := by
  obtain ⟨Z, z, hz, hfin⟩ := hG.hasFiniteCenter
  let : Finite (rationalPoints Z) :=
    Langlands.AlgebraicGeometry.PointTopology.finite_rationalPoint_of_isFinite k Z.X
  have he : schemeCenterPoints G = Subgroup.center (rationalPoints G) :=
    infiniteFieldCenterComparison k G hG.isConnectedReductive
  rw [← he, schemeCenterPoints, ← hz.2]
  exact (Set.finite_range (rationalPoints.map z)).to_subtype

end Langlands.GroupScheme

namespace Langlands.Stabilization.Descent.DescentGeometry

open GroupScheme GeometricCoefficients TwistedElliptic

/-- The conclusions hold on the original group of the triplet via the host isomorphism. -/
theorem particularGroup : ParticularGroupStatement := by
  intro F _ _ X h
  have hG : IsSimplyConnected X.group.G :=
    IsSimplyConnected.of_iso h.e (AffineWeil.isSimplyConnected F h.E h.H h.sc)
  refine ⟨hG, ?_⟩
  have hΩ := isSimplyConnectedFieldExtension F (AlgebraicClosure F) X.group.G hG
  let := hΩ.isSemisimple.finite_center_rationalPoints
  exact Finite.of_equiv _ (Subgroup.centerCongr
    (GaloisPointComparison.baseChangeCoeffEquiv F (AlgebraicClosure F) X.group.G)).toEquiv

end Langlands.Stabilization.Descent.DescentGeometry
