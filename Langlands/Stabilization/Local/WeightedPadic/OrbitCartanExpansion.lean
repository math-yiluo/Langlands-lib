import Langlands.Stabilization.Local.WeightedPadic.OrbitCapStability
import Langlands.Stabilization.Local.WeightedPadic.OrbitMatrixRealization

/-! # Common Cartan truncation for the compact-picture orbit entries -/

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

/-- A single window for all Fourier data and actual matrices, before constant extraction. -/
def OrbitCartanExpansion : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∀ m : OrbitMeasure X.D.dg (fixedCenter X),
      ∃ C : OrbitCartan X, ∀ (s : RationalSourceFourierData.{0,0} X.G)
        (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)
        (D : OrbitMatrixData X s t), Nonempty (OrbitEntryExpansion C m D.matrix)

#check OrbitCartanExpansion

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
