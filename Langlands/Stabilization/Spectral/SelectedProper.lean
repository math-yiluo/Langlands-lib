import Langlands.Stabilization.Spectral.TraceCriterion

/-! # Proper compressions and Fourier inversion at fixed spectral labels -/


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w

/-- Rapid decay and inversion of the proper terms for restricted tensors.
The estimate also applies jointly to any finite set of spectral labels. -/
def SelectedProperStatement : Prop :=
  ∀
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w})
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (S : Slice B) (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))
    (labels : Set (Label F G D.hsmooth)) [Finite labels] (s : labels)
    {f : AdelicGroupPoints F G → ℂ} (_ : IsRestrictedTensor D.hsmooth L.L V f)
    (hf : Integrable f Measure.haar),
    let P := R.terms h s.val L.L V
    let Z := fun (i : R.Pair) (j : labels) p => (piDisc j.val L.L V B P hf p).proper i
    (∀ i : R.Pair, TraceNormEstimate (Z i) ∧
      ∀ (j : labels) (r : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ p,
        IsTraceClass (Z i j p) ∧
        let W := selectedSpan ((selected j.val L.L V B P).selected i.1)
        ∀ (I : Set W) (b : HilbertBasis I ℂ W),
          traceNormIn b (Z i j p) ≤ C * ((1 + ‖p‖) ^ r)⁻¹) ∧
    ∀ hk : Integrable (fun g => B.splitTest f (g, 0)) S.measure,
      let X := R.fibreOp h S s.val L.L V hk
      (∀ i : R.Pair, IsTraceClass (X i) ∧ Integrable (fun p => operatorTrace (Z i s p)) ∧
        (∫ p, operatorTrace (Z i s p)) = operatorTrace (X i)) ∧
      ∀ T J, R.Realizes h T → R.Standard J →
        let t := fun p => R.mwSum h s.val L.L V hf p T J
        Integrable t ∧ (∫ p, t p) = R.orbitSum h S s.val L.L V hk

end Langlands.Stabilization.Spectral
