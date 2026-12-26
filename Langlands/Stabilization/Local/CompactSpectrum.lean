import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Continuous and absolutely summable discrete traces of compact tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.CompactSpectrum

open Spectral

/-- Joint bounds over all pairs of labels for the compact test before
the Fourier inversion of X.7.2. The counts are for the untwisted actions. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum P.induction.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ)
    (K : AdelicLevels F G) (V : Finset (FinitePlace F)) (f : D.Test),
    let J := CanonicalInfinitesimalCharacter F G D.smooth × K.Character V
    let t := fun j : J => P.value K V j.1 j.2 f
    (∀ j, Continuous (t j) ∧ Integrable (t j)) ∧
    Summable (fun j => ∫ p, ‖t j p‖) ∧
    (∃ w : J → ℝ, Summable w ∧ ∀ j p, ‖t j p‖ ≤ w j) ∧
    ∀ X, Summable (fun j : J => ‖P.atHeight K V j.1 j.2 f X‖)

end Langlands.Stabilization.Local.CompactSpectrum
