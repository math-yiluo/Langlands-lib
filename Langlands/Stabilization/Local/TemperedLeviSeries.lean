import Langlands.Stabilization.Local.InductionTrace
import Langlands.Stabilization.Local.ScalarTraces
import Langlands.Stabilization.Local.WeightedPadic.CentralVanishing
import Langlands.Stabilization.Local.LeviProduct
import Langlands.Stabilization.Local.CutSum
import Langlands.Stabilization.Local.PlaceSeries

/-! # Finite-place epsilon series detected by tempered characters -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ContDiff FourierTransform
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open Langlands.HarmonicAnalysis
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.TemperedLeviSeries
open LeviPeak Weighted WeightedPadic Conventions FiniteEpsilon PadicTraceBound AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  Weighted.twistedPointTotallyDisconnected

universe u

/-- At the nonzero insertions require global characters to span the local
ones, the defect to be cuspidal, and rapid decay against tempered traces. -/
def Conditions {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {H : AdelicTwist F M} {R : ProperLeviMap D H}
    {V : Finset (FinitePlace F)} (S : Family R V) (f : S.Test) : Prop :=
  ∀ i : ↥V, let q := Twisted.epsilon (S.C i) (S.B i) (f i)
    q ≠ 0 → FinitePlaceHeight.Spans (S.A i).levi ∧ EpsilonBound.Cuspidal q ∧
      Schwartz.IsSchwartzClass (sourceChart (S.A i).levi.X)
        (Unitary.trace '' ScalarTraces.spectrum.{u} (S.A i).levi.X) q

/-- Absolute convergence for the finite-place insertion with an independent
away test in each summand. The series converges uniformly in the height. -/
def Statement : Prop :=
  TwistedIwasawa.Statement → InductionEntries.Statement → InductionKernel.Statement.{u} →
  InductionTrace.Statement.{u} → CentreInduction.Statement.{u} →
  ScalarTraces.Statement.{u} → OrbitDetection.Statement.{u} → HeightLatticeLaws →
  TemperedTraceStatement.{u,0} → TraceOrbitsStatement.{u,0} → CentralVanishingStatement.{u,0,0} →
  CentreHeights.Statement → EpsilonLift.Statement.{u} → EpsilonBound.Statement.{u} →
  LeviProduct.Statement → CutSum.Statement → PlaceSeries.Statement →
  ProjectedHeightStatement.{0} → FinitePlaceHeight.Statement → PlacePieces.Statement →
  HeightChart.AlmostCompactStatement.{0,0} → AdelicCuts.Statement → PlaceDerivative.Statement →
  LeviConvergence.Statement → HeightDecay.Statement.{0} → IsotypicSeries.Statement.{0,0} →
  EllipticSeries.Statement → HeightFibre.Statement → CompactSpectrum.Statement → LeviSeries.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {H : AdelicTwist F M} {R : ProperLeviMap D H}
    (L : AdelicDiscreteModel H)
    (_ : CountedDiscreteSpectrum L.induction.hsmooth
      (canonicalL2RightAction F M centralSplitTorusCharacter L.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum L.induction.hsmooth (L.family.source L.inputs l).ρ)
    {V : Finset (FinitePlace F)} (S : Family R V) (f : S.Test), Conditions.{u} S f →
    ∃ (e : ∀ i : ↥V, rationalPoints (S.A i).levi.X.G ≃ₜ* PlaceGroupPoints F M (.inr i.val))
      (u : ∀ i, SchwartzBruhat (rationalPoints (S.A i).levi.X.G))
      (g : ∀ i, (twistedHeight (S.A i).levi.X.α).ac),
    (∀ i x, ofPlace F M (.inr i.val) (e i x) = (S.A i).levi.single x) ∧
    (∀ i, (S.A i).levi.X.tests.classOf (u i) = (S.A i).L.constant S.laws (f i).val) ∧
    (∀ i, let q := Twisted.epsilon (S.C i) (S.B i) (f i)
      (sourceChart (S.A i).levi.X).almost.classOf (g i) = q ∧ Integrable (g i).val Measure.haar ∧
      (g i = 0 ↔ q = 0) ∧ (g i ≠ 0 → AdmissibleCharacter (S.A i).levi.X)) ∧
    S.total (PiTensorProduct.tprod ℂ f) = ∑ i : ↥V, PiTensorProduct.tprod ℂ (fun j : ↥V =>
      (sourceChart (S.A j).levi.X).almost.classOf
        (if j = i then g j else (twistedHeight (S.A j).levi.X.α).includeTest (u j))) ∧
    ∀ v : ↥V → H.Test, ∃ h : Cut L,
      (∀ a, let x := fun i : ↥V => (e i).symm (atPlace F M (.inr i.val) a)
            h.h a = ∑ i : ↥V, ((g i).val (x i) * ∏ j ∈ Finset.univ.erase i, (u j).val (x j)) *
              (v i).val (LeviProduct.rest (V := V) Finset.univ a)) ∧
      (∀ X, ContDiff ℝ ∞ (h.b X)) ∧
      ∀ (K : AdelicLevels F M) (W : Finset (FinitePlace F)),
      (V ⊆ W → (∀ i, g i ≠ 0 → IsUnitOff K.L W (v i).val) →
        ∀ X, IsUnitOff K.L W (h.test X).val) ∧
      Absolute h K W ∧ (∀ j : Labels H K W, Continuous (height h j) ∧ Integrable (height h j) ∧
        ∀ X, 𝓕⁻ (frequency h j) X = height h j X ∧
          ‖height h j X‖ ≤ ∫ r, ‖frequency h j r‖) ∧
      (∀ X, Summable (fun j : Labels H K W => height h j X)) ∧
      TendstoUniformly (fun t : Finset (Labels H K W) => fun X => ∑ j ∈ t, height h j X)
        (fun X => ∑' j : Labels H K W, height h j X) Filter.atTop

#check Conditions
#check Statement

end Langlands.Stabilization.Local.TemperedLeviSeries
