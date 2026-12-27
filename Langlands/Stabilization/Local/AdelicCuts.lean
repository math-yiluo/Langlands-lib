import Langlands.Stabilization.Local.HeightFibre

/-! # Building almost compact adelic tests from compact height pieces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.AdelicCuts

open Spectral LeviPeak

/-- A sum of compact tests with locally finite height supports admits
all smooth compact cuts, preserving every common outside unit. At one
height only the finitely many pieces over that height contribute. -/
def Statement : Prop :=
  HeightFibre.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D) {I : Type}
    (v : I → D.Test) (s : I → Set P.A), LocallyFinite s →
    (∀ i a, P.B.height a ∉ s i → (v i).val a = 0) →
    let u := fun a => ∑' i, (v i).val a
    let units := fun f : D.Test => ∀ (K : AdelicLevels F G) (V : Finset (FinitePlace F)),
      (∀ i, IsUnitOff K.L V (v i).val) → IsUnitOff K.L V f.val
    (∀ b : P.A → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
      ∃ (T : Finset I) (f : D.Test),
        (∀ i, i ∈ T ↔ (s i ∩ tsupport b).Nonempty) ∧ units f ∧
        ∀ a, f.val a = b (P.B.height a) * u a ∧
          f.val a = b (P.B.height a) * ∑ i ∈ T, (v i).val a) ∧
    ∃ h : Cut P, h.h = u ∧ (∀ X, ContDiff ℝ ∞ (h.b X) ∧ units (h.test X)) ∧
      ∀ X, ∃ T : Finset I, (∀ i, i ∈ T ↔ X ∈ s i) ∧
      ∀ (_ : CountedDiscreteSpectrum P.induction.hsmooth
        (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
        (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ)
        (K : AdelicLevels F G) (V : Finset (FinitePlace F)) (j : Labels D K V),
        height h j X = ∑ i ∈ T, P.atHeight K V j.1 j.2 (v i) X

end Langlands.Stabilization.Local.AdelicCuts
