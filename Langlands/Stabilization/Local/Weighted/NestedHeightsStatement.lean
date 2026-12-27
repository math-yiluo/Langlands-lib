import Langlands.Stabilization.Local.Weighted.NestedHeights

/-! # Fixed height components in the perturbation formula -/

noncomputable section
open Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open HarmonicAnalysis Endoscopy.Weighted.OrbitalGerm Twisted GMFamily
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w

open PerturbedRows

def NestedHeightsLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ {X M : SourceSpace F} {L : SourceLevi X M} (U : InvariantInputs L)
      (d : sourceGeom M) (p : rationalPoints M.G) (V : Dist (sourceChart X).almost),
      PointHeight U d p → FiniteComponents (sourceChart X) V →
      V.comp (sourceChart X).ofCompact = U.row d → ∀ x,
      V x = U.row d ((sourceChart X).component
        ((twistedHeight X.α).height (L.L.chart.j p)) x)) ∧
    ∀ {X M : SourceSpace F} {L : SourceLevi X M} {p : rationalPoints M.G}
      (A : PointPerturbation.{w} L p) (I : InvariantInputs L) (B : PerturbedRows A I),
      (∀ᶠ t in 𝓝 (1 : Torus F A.T), ∀ l k h,
        (twistedHeight (I.levis k).Y.α).height
            ((B.middle l k h).L.chart.j ((B.lower l).L.chart.j (A.D.cen t * p))) =
          (twistedHeight (I.levis k).Y.α).height ((I.levis k).lower.L.chart.j p)) ∧
      ∀ d : sourceGeom M, B.Restrictions → (∀ k, PointHeight (B.base k) d p) →
      (∀ᶠ t in 𝓝[A.directions] 1, ∀ l k h, PointHeight (B.branch l k h) (B.translated l t)
        ((B.lower l).L.chart.j (A.D.cen t * p))) →
      (∀ f : X.tests.Test, ∀ᶠ t in 𝓝[A.directions] 1, ∀ l,
        (B.ambient l).J (B.translated l t) f = A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t l) →
      B.Compatible d

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.NestedHeightsLaws
