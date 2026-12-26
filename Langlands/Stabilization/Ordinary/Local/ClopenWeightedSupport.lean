import Langlands.Stabilization.Local.TwistedPerturbation

/-! # Support of weighted rows over clopen sets of Levi parameters -/

open Filter Topology Langlands Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.Twisted
open Langlands.HarmonicAnalysis Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

universe w

/-- The raw weighted row of a geometric input over a clopen set only sees
conjugates of points from that set in the Levi chart. -/
def ClopenWeightedSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F) (L : SourceLevi X M)
    (I : InvariantInputs L), PointExpansion.{w} I →
    ∀ (T : Type) [TopologicalSpace T] (P : OrbitParameter M.α T) (V : Set T),
    IsClopen V → ∀ x : sourceGeom M, x.val ∈ (sourceTests M.d P).supported V →
    ∀ f : SchwartzBruhat (rationalPoints X.G),
      (∀ y, P.value y ∈ V → ∀ g, f ((rationalTwist X.α).conj g (L.L.chart.j y)) = 0) →
      I.J x f = 0

end Langlands.Stabilization.Ordinary.Local
