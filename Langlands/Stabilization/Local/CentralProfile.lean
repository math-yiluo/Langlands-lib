import Langlands.Stabilization.Local.CentralDiscrete
import Langlands.Stabilization.Local.CompactSpectrum
import Langlands.Stabilization.Local.HeightFibre
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Schwartz profiles on the fixed split centre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj FourierTransform SchwartzMap ContDiff
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.CentralProfile

open Spectral LeviPeak

/-- Spread the restriction of an adelic test to height zero along the
canonical lift of the fixed split height space. -/
def spread {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} (P : AdelicDiscreteModel D)
    (f : D.Test) (φ : P.A → ℂ) (a : AdelicGroupPoints F G) : ℂ :=
  φ (P.B.height a) * f.val (a * P.B.lift (-P.B.height a))

/-- The frequency coefficients are the Schwartz transform times the
original height-zero coefficients, with summable rapid bounds. -/
def Statement : Prop :=
  CentralDiscrete.Statement.{0,0} → HeightFibre.Statement → CompactSpectrum.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D)
    (f : D.Test) (φ : 𝓢(P.A, ℂ)),
    (∀ b : P.A → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
      ∃ g : D.Test, g.val = spread P f b ∧
        ∀ (K : AdelicLevels F G) (V : Finset (FinitePlace F)), IsUnitOff K.L V f.val →
          IsUnitOff K.L V g.val) ∧
    ∃ h : Cut P, h.h = spread P f φ ∧ (∀ X, ContDiff ℝ ∞ (h.b X)) ∧
    ∀ (K : AdelicLevels F G) (V : Finset (FinitePlace F)),
      (IsUnitOff K.L V f.val → ∀ X, IsUnitOff K.L V (h.test X).val) ∧
      ∀ (_ : CountedDiscreteSpectrum P.induction.hsmooth
        (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
        (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ),
      let c := fun j : Labels D K V => P.atHeight K V j.1 j.2 f 0
      (∀ (j : Labels D K V) X, height h j X = c j * φ X ∧
        frequency h j X = c j * (𝓕 (φ : P.A → ℂ)) X ∧
        𝓕⁻ (frequency h j) X = height h j X) ∧
      Absolute h K V ∧
      (∀ N : ℕ, ∃ w : Labels D K V → ℝ, Summable w ∧
        ∀ j p, (1 + ‖p‖)^N * ‖frequency h j p‖ ≤ w j) ∧
      ∀ X, Summable (fun j : Labels D K V => height h j X)

#check spread
#check Statement

end Langlands.Stabilization.Local.CentralProfile
