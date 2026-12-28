import Langlands.Stabilization.Local.CompactSpectrum
import Langlands.Stabilization.Local.LeviPeak
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Recovering Schwartz height functions from finitely many compact cuts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj FourierTransform SchwartzMap
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.HeightSampling

open Spectral LeviPeak

/-- A finite-dimensional span of Schwartz height functions allows the
compact spectrum theorem at finitely many heights to control all labels. -/
def Statement : Prop :=
  CompactSpectrum.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum P.induction.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ)
    (K : AdelicLevels F G) (V : Finset (FinitePlace F)) (h : Cut P)
    (r : Labels D K V → 𝓢(P.A, ℂ)), (∀ j X, height h j X = r j X) →
    let U := Submodule.span ℂ (Set.range r)
    FiniteDimensional ℂ U →
    (∃ (T : Finset P.A) (b : ↥T → 𝓢(P.A, ℂ)), T.card ≤ Module.finrank ℂ U ∧
      (∀ i, b i ∈ U) ∧ ∀ j, r j = ∑ i : ↥T,
        P.atHeight K V j.1 j.2 (h.test i.val) i.val • b i) ∧
    (∀ ℓ : 𝓢(P.A, ℂ) →ₗ[ℂ] ℂ, Summable (fun j => ℓ (r j))) ∧
    Absolute h K V ∧
    (∀ N : ℕ, ∃ w : Labels D K V → ℝ, Summable w ∧ ∀ j p,
      (1 + ‖p‖)^N * (‖height h j p‖ + ‖frequency h j p‖) ≤ w j) ∧
    (∀ j : Labels D K V, Continuous (height h j) ∧ Integrable (height h j) ∧
      ∀ X, 𝓕⁻ (frequency h j) X = height h j X) ∧
    ∀ X, Summable (fun j : Labels D K V => height h j X)

#check Statement

end Langlands.Stabilization.Local.HeightSampling
