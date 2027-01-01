import Langlands.Stabilization.Local.WeightedPadic.OrbitChambers

/-! # Valuation support on a single ordinary orbit -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace


open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

open Plancherel

/-- The normalized integral preserves support in the rational valuation image.
The heights allowed in the outer variable are uniform over the ordinary data. -/
def OrbitHeightSupport : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X : SourceSpace F),
    let p := rationalValuationImageProjection X.G
    (∀ (s : RationalSourceFourierData.{0,0} X.G)
      (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)
      (h : SchwartzBruhat (rationalPoints X.G)) (y : rationalPoints X.G),
      orbitCharacter X s t h y ≠ 0 → ∃ x, h x ≠ 0 ∧ p x = p y) ∧
    ∀ h f : SchwartzBruhat (rationalPoints X.G), ∃ E : Finset (rationalDiscreteValuationImage X.G),
      ∀ (s : RationalSourceFourierData.{0,0} X.G)
        (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)
        (g : rationalPoints X.G), p (g⁻¹ * rationalPoints.mapEquiv X.α g) ∉ E →
          (∫ y, star (f y) * ((X.D.ω g : ℂ) *
            orbitCharacter X s t h ((rationalTwist X.α).conj g y)) ∂X.D.dg) = 0

#check OrbitHeightSupport

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
