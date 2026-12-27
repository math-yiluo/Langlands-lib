import Langlands.Stabilization.Local.AdelicCuts

/-! # Finite sums of almost compact Levi terms at a common height -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff FourierTransform
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.CutSum
open Spectral LeviPeak

/-- Choose smooth cuts on a finite sum, preserving outside units. The
normalized heights and frequencies add and absolute convergence is preserved. -/
def Statement : Prop :=
  AdelicCuts.Statement → HeightFibre.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} (L : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum L.induction.hsmooth
      (canonicalL2RightAction F M centralSplitTorusCharacter L.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum L.induction.hsmooth (L.family.source L.inputs l).ρ)
    {I : Type} [Fintype I] (h : I → Cut L), (∀ i X, ContDiff ℝ ∞ ((h i).b X)) →
    ∃ k : Cut L, (∀ a, k.h a = ∑ i, (h i).h a) ∧ (∀ X, ContDiff ℝ ∞ (k.b X)) ∧
    ∀ (K : AdelicLevels F M) (V : Finset (FinitePlace F)),
      (∀ X, (∀ i, IsUnitOff K.L V ((h i).test X).val) → IsUnitOff K.L V (k.test X).val) ∧
      (∀ j : Labels D K V, ∀ X, height k j X = ∑ i, height (h i) j X) ∧
      ((∀ i, Absolute (h i) K V ∧ ∀ j : Labels D K V,
        Continuous (height (h i) j) ∧ Integrable (height (h i) j)) →
       Absolute k K V ∧ (∀ j : Labels D K V,
         (∀ p, frequency k j p = ∑ i, frequency (h i) j p) ∧
         Continuous (height k j) ∧ Integrable (height k j) ∧
         ∀ X, 𝓕⁻ (frequency k j) X = height k j X ∧
           ‖height k j X‖ ≤ ∫ r, ‖frequency k j r‖) ∧
       ∀ X, Summable (fun j : Labels D K V => height k j X))

end Langlands.Stabilization.Local.CutSum
