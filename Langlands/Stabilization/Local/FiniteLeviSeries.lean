import Langlands.Stabilization.Local.LeviProduct
import Langlands.Stabilization.Local.EpsilonSeries
import Langlands.Stabilization.Local.CutSum

/-! # The sum of finite-place insertions in the adelic Levi test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ContDiff FourierTransform
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open Langlands.HarmonicAnalysis
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.FiniteLeviSeries
open LeviPeak Weighted Conventions FiniteEpsilon PadicTraceBound AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {H : AdelicTwist F M} {R : ProperLeviMap D H}
  {V : Finset (FinitePlace F)} (S : Family R V)

/-- The selected places satisfy the spanning condition. Outside them require
vanishing of the local defect on the test under consideration. -/
def Conditions (f : S.Test) (s : Finset (↥V)) : Prop :=
  ∀ i : ↥V, let q := Twisted.epsilon (S.C i) (S.B i) (f i)
    (i ∉ s → q = 0) ∧ (i ∈ s → FinitePlaceHeight.Spans (S.A i).levi ∧ EpsilonBound.Cuspidal q ∧
      ∃ (A : TwistedSplitComponent (S.A i).levi.X.α) (E : Set (Unitary.{u} (S.A i).levi.X)),
        EpsilonLift.FiniteHeights A ∧ EpsilonSeries.Separation S.laws A E ∧
        Schwartz.IsSchwartzClass (sourceChart (S.A i).levi.X) (Unitary.trace '' E) q)

/-- The finite sum on the adelic Levi represents the total epsilon tensor,
with absolute convergence and inversion at every height. -/
def Statement : Prop :=
  LeviProduct.Statement → CutSum.Statement → EpsilonSeries.Statement.{u} →
  EpsilonLift.Statement.{u} → EpsilonBound.Statement.{u} → PlaceSeries.Statement →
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
    {V : Finset (FinitePlace F)} (S : Family R V) (f : S.Test) (s : Finset (↥V)),
    Conditions.{u} S f s →
    ∃ (e : ∀ i : ↥V, rationalPoints (S.A i).levi.X.G ≃ₜ* PlaceGroupPoints F M (.inr i.val))
      (u : ∀ i, SchwartzBruhat (rationalPoints (S.A i).levi.X.G))
      (g : ∀ i, (twistedHeight (S.A i).levi.X.α).ac),
    (∀ i x, ofPlace F M (.inr i.val) (e i x) = (S.A i).levi.single x) ∧
    (∀ i, (S.A i).levi.X.tests.classOf (u i) = (S.A i).L.constant S.laws (f i).val) ∧
    (∀ i, (sourceChart (S.A i).levi.X).almost.classOf (g i) =
      Twisted.epsilon (S.C i) (S.B i) (f i) ∧ Integrable (g i).val Measure.haar ∧
      (i ∉ s → g i = 0)) ∧
    S.total (PiTensorProduct.tprod ℂ f) = ∑ i : ↥V, PiTensorProduct.tprod ℂ (fun j : ↥V =>
      (sourceChart (S.A j).levi.X).almost.classOf
        (if j = i then g j else (twistedHeight (S.A j).levi.X.α).includeTest (u j))) ∧
    ∀ v : H.Test, ∃ h : Cut L,
      (∀ a, let x := fun i : ↥V => (e i).symm (atPlace F M (.inr i.val) a)
            h.h a = (∑ i : ↥V, (g i).val (x i) *
              ∏ j ∈ Finset.univ.erase i, (u j).val (x j)) * v.val (LeviProduct.rest (V := V) Finset.univ a)) ∧
      (∀ X, ContDiff ℝ ∞ (h.b X)) ∧
      ∀ (K : AdelicLevels F M) (W : Finset (FinitePlace F)),
      (V ⊆ W → IsUnitOff K.L W v.val → ∀ X, IsUnitOff K.L W (h.test X).val) ∧
      Absolute h K W ∧ (∀ j : Labels H K W, Continuous (height h j) ∧ Integrable (height h j) ∧
        ∀ X, 𝓕⁻ (frequency h j) X = height h j X ∧
          ‖height h j X‖ ≤ ∫ r, ‖frequency h j r‖) ∧
      ∀ X, Summable (fun j : Labels H K W => height h j X)

end Langlands.Stabilization.Local.FiniteLeviSeries
