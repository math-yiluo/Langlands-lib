import Langlands.Stabilization.Local.Weighted.CentralComparison

/-! # Separation of the maximal logarithmic term and the constant comparison -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted.Expansions

namespace Langlands.Stabilization.Local.Weighted

/-- The comparison step of MW III.7.4(3)–(4) at positive relative rank. -/
def CentralComparisonLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) (C : ComparisonInputs t L)
    (P : ComparisonDomain) (laws : DescentLaws.{0}),
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    EquisingularExpansion L false M.tests.eval {C.E.integral C.stable, C.invariant.integral} →
    EndoscopicWeightedIdentityRegular C →
    (∀ O (v : sourceOver M O) (D : CentralPair P C laws v),
      (∀ J ∈ classes D.chart.S D.chart.n, D.ρ J = D.σ J) ∧
        C.E.integral C.stable v.val = C.invariant.integral v.val) ∧
    (sourceGeom M ≤ Submodule.span ℂ (comparisonGenerators P C laws) →
      EndoscopicWeightedIdentity C)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.CentralComparisonLaws
