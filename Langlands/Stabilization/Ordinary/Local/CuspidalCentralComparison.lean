import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation

/-! # Central deformation on tests with vanishing constant term -/

open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted.Expansions
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Distributions admitting the two central expansions with common
intermediate inputs. The two families of ambient coefficients are arbitrary. -/
def cuspidalComparisonGenerators {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (P : ComparisonDomain)
    (C : ComparisonInputs t L) (laws : DescentLaws.{0}) : Set (Dist M.tests) :=
  {δ | ∃ O, ∃ v : sourceOver M O, v.val = δ ∧
    ∃ (A : CentralChart L O) (H : Type) (_ : Fintype H) (m : H → MiddleTerm P t L A.I)
      (ρ σ : A.Coefficients laws),
    A.Develops v C.invariant.integral (fun f => ∑ i,
      germ F A.I fun a => (m i).rows.invariant.integral ((m i).coefficient a).val f) ρ ∧
    A.Develops v (C.E.integral C.stable) (fun f => ∑ i,
      germ F A.I fun a => (m i).rows.E.integral (m i).rows.stable ((m i).coefficient a).val f) σ}

/-- Compare on a single test, first on the equisingular domain and then
on the span of the distributions admitting central deformations. -/
def CuspidalCentralComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L),
    EquisingularExpansion L false M.tests.eval {C.E.integral C.stable, C.invariant.integral} →
    ∀ (f : X.tests.Q), (∀ p ∈ L.L.regular, weightedDefect C (M.tests.eval p) f = 0) →
    (∀ δ ∈ equisingularSupport L, weightedDefect C δ f = 0) ∧
    ∀ (P : ComparisonDomain) (laws : DescentLaws.{0}), L.constant laws f = 0 →
      LocalInductionHypotheses (ComparisonAssertion P) t L →
      ∀ δ ∈ Submodule.span ℂ (cuspidalComparisonGenerators P C laws), weightedDefect C δ f = 0

end Langlands.Stabilization.Ordinary.Local
