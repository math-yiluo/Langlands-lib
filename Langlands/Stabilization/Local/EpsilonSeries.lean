import Langlands.Stabilization.Local.EpsilonLift
import Langlands.Stabilization.Local.PlaceSeries

/-! # The adelic Levi series with a finite-place epsilon factor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff FourierTransform Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.IsotypicTrace
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.EpsilonSeries

open LeviPeak AdelicInduction Weighted Conventions EpsilonBound PadicTraceBound
open HarmonicAnalysis HarishChandraSchwartz
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  Weighted.twistedPointTotallyDisconnected

universe u

/-- At each level, imaginary twists of the selected representations separate
compact orbital classes. Require the reduction modulo proper induction with
finite central characters for the selected representatives before twisting. -/
def Separation {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] {X : SourceSpace k}
    (laws : DescentLaws.{0}) (A : TwistedSplitComponent X.α) (E : Set (Unitary.{u} X)) : Prop :=
  ∀ K : CompactOpenSubgroup (rationalPoints X.G),
    ∃ (U : Set (rationalPoints A.A.toGrp →* Circle)) (Ω : Set (Unitary.{u} X)),
    Reduction laws A U Ω E ∧ ∀ φ : SchwartzBruhat (rationalPoints X.G),
      IsBiInvariant K.toSubgroup φ.val → (∀ π ∈ Ω, ∀ s, π.compact φ s = 0) →
      X.tests.classOf φ = 0

/-- Passage from compact trace separation to finite detection on each height,
then absolute convergence for the actual epsilon insertion in the adelic Levi. -/
def Statement : Prop :=
  (∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] {X : SourceSpace k}
    (laws : DescentLaws.{0}) (A : TwistedSplitComponent X.α) (E : Set (Unitary.{u} X)),
    Separation laws A E → EpsilonLift.Detects A E) ∧
  (EpsilonLift.Statement.{u} → EpsilonBound.Statement.{u} → PlaceSeries.Statement →
  ProjectedHeightStatement.{0} → FinitePlaceHeight.Statement → PlacePieces.Statement →
  HeightChart.AlmostCompactStatement.{0,0} → AdelicCuts.Statement → PlaceDerivative.Statement →
  LeviConvergence.Statement → HeightDecay.Statement.{0} → IsotypicSeries.Statement.{0,0} →
  EllipticSeries.Statement → HeightFibre.Statement → CompactSpectrum.Statement → LeviSeries.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {H : AdelicTwist F M} {R : ProperLeviMap D H} (L : AdelicDiscreteModel H)
    (_ : CountedDiscreteSpectrum L.induction.hsmooth
      (canonicalL2RightAction F M centralSplitTorusCharacter L.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum L.induction.hsmooth (L.family.source L.inputs l).ρ)
    (p : FinitePlace F) (P : AtLevi R p) (C : ComparisonInputs P.t P.L)
    {Z : Type} [TopologicalSpace Z] (B : Twisted.Coordinates P.ambient.X Z)
    (f : Twisted.tests P.t B.P.value) (laws : DescentLaws.{0})
    (A : TwistedSplitComponent P.levi.X.α) (E : Set (Unitary.{u} P.levi.X)),
    let q := Twisted.epsilon C B f
    FinitePlaceHeight.Spans P.levi → EpsilonLift.FiniteHeights A → Separation laws A E →
    Cuspidal q → Schwartz.IsSchwartzClass (sourceChart P.levi.X) (Unitary.trace '' E) q →
    ∃ g : (twistedHeight P.levi.X.α).ac, (sourceChart P.levi.X).almost.classOf g = q ∧
      Integrable g.val Measure.haar ∧ ∀ v : H.Test, ∃ h : Cut L,
      (∀ x (z : awaySubgroup F M p), h.h (P.levi.single x * z.val) = g.val x * v.val z.val) ∧
      (∀ X, ContDiff ℝ ∞ (h.b X)) ∧
      ∀ (K : AdelicLevels F M) (V : Finset (FinitePlace F)),
      (p ∈ V → IsUnitOff K.L V v.val → ∀ X, IsUnitOff K.L V (h.test X).val) ∧
      Absolute h K V ∧ (∀ j : Labels H K V, Continuous (height h j) ∧ Integrable (height h j) ∧
        ∀ X, 𝓕⁻ (frequency h j) X = height h j X ∧
          ‖height h j X‖ ≤ ∫ r, ‖frequency h j r‖) ∧
      ∀ X, Summable (fun j : Labels H K V => height h j X))

end Langlands.Stabilization.Local.EpsilonSeries
