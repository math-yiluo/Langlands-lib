import Langlands.Stabilization.Local.PlacePieces
import Langlands.Stabilization.Local.PlaceDerivative
import Langlands.Stabilization.Local.FinitePlaceHeight
import Langlands.Stabilization.Local.LeviConvergence

/-! # Absolute convergence with one integrable almost compact factor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff FourierTransform
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.IsotypicTrace
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Endoscopy.SimultaneousTransfer
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.PlaceSeries

open Spectral LeviPeak AdelicInduction Weighted Conventions
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  Weighted.twistedPointTotallyDisconnected

/-- At one place satisfying the invariant character condition an integrable
almost compact local test gives absolute convergence and Fourier inversion
on every height fibre of the adelic Levi spectrum. -/
def Statement : Prop :=
  ProjectedHeightStatement.{0} → FinitePlaceHeight.Statement → PlacePieces.Statement →
  HeightChart.AlmostCompactStatement.{0,0} → AdelicCuts.Statement → PlaceDerivative.Statement →
  LeviConvergence.Statement → HeightDecay.Statement.{0} → IsotypicSeries.Statement.{0,0} →
  EllipticSeries.Statement → HeightFibre.Statement → CompactSpectrum.Statement → LeviSeries.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} (L : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum L.induction.hsmooth
      (canonicalL2RightAction F M centralSplitTorusCharacter L.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum L.induction.hsmooth (L.family.source L.inputs l).ρ)
    (p : FinitePlace F) (C : Component D p), FinitePlaceHeight.Spans C →
    ∀ (g : (twistedHeight C.X.α).ac) (v : D.Test), Integrable g.val Measure.haar →
    ∃ h : Cut L, (∀ x (z : awaySubgroup F M p), h.h (C.single x * z.val) = g.val x * v.val z.val) ∧
      (∀ X, ContDiff ℝ ∞ (h.b X)) ∧
      ∀ (K : AdelicLevels F M) (V : Finset (FinitePlace F)),
      (p ∈ V → IsUnitOff K.L V v.val → ∀ X, IsUnitOff K.L V (h.test X).val) ∧
      Absolute h K V ∧ (∀ j : Labels D K V, Continuous (height h j) ∧ Integrable (height h j) ∧
        ∀ X, 𝓕⁻ (frequency h j) X = height h j X ∧
          ‖height h j X‖ ≤ ∫ r, ‖frequency h j r‖) ∧
      ∀ X, Summable (fun j : Labels D K V => height h j X)

end Langlands.Stabilization.Local.PlaceSeries
