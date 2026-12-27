import Langlands.Stabilization.Local.HeightFibre

/-! # Absolute convergence from compact pieces of an almost compact Levi test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.LeviSeries

open Spectral LeviPeak

/-- A sufficient criterion for the absolute convergence in X.7.3.
The height supports need only be point-finite with uniformly bounded
volume. The summability condition concerns compact tests. -/
def Statement : Prop :=
  HeightFibre.Statement → CompactSpectrum.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} (L : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum L.induction.hsmooth
      (canonicalL2RightAction F M centralSplitTorusCharacter L.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum L.induction.hsmooth (L.family.source L.inputs l).ρ)
    (K : AdelicLevels F M) (V : Finset (FinitePlace F))
    (h : Cut L) (v : ℕ → D.Test) (s : ℕ → Set L.A),
    (∀ n, MeasurableSet (s n)) → (∃ C : ℝ, ∀ n, volume (s n) ≤ ENNReal.ofReal C) →
    (∀ X, {n | X ∈ s n}.Finite) → (∀ n a, L.B.height a ∉ s n → (v n).val a = 0) →
    (∀ a, h.h a = ∑' n, (v n).val a) →
    Summable (fun b : Labels D K V × ℕ => ∫ p, ‖L.value K V b.1.1 b.1.2 (v b.2) p‖) →
    Absolute h K V ∧ ∀ j : Labels D K V,
      Continuous (height h j) ∧ Integrable (height h j) ∧
      (∀ X, HasSum (fun n => L.atHeight K V j.1 j.2 (v n) X) (height h j X)) ∧
      ∀ p, HasSum (fun n => L.value K V j.1 j.2 (v n) p) (frequency h j p)

end Langlands.Stabilization.Local.LeviSeries
