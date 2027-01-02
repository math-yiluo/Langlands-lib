import Langlands.Stabilization.Local.WeightedPadic.OrbitCapStability
import Langlands.Stabilization.Local.WeightedPadic.OrbitMatrixRealization

/-! # Valuation support before contracting the compact-picture matrix -/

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
open HarishChandraSchwartz.RationalSourceFourierData Plancherel
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv
  rationalInducedNonarchimedean rationalInducedSecondCountable

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- The same finite set of differences of test heights works for every entry. -/
def OrbitEntryHeightSupport : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X : SourceSpace F),
    let p := rationalValuationImageProjection X.G
    ∀ h f : SchwartzBruhat (rationalPoints X.G), ∃ E : Finset (rationalDiscreteValuationImage X.G),
      (∀ a ∈ E, ∃ x y, h x ≠ 0 ∧ f y ≠ 0 ∧ p x * (p y)⁻¹ = a) ∧
      ∀ (s : RationalSourceFourierData.{0,0} X.G)
        (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)
        (D : OrbitMatrixData X s t) i j q, orbitMovingHeight X q ∉ E → D.matrix.entry h f i j q = 0

#check OrbitEntryHeightSupport

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
