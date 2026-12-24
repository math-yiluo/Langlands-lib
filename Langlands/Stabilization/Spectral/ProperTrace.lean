import Langlands.Stabilization.Spectral.TraceCriterion

/-! # Proper terms from discrete traces on the inducing Levis -/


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

/-- Absolute convergence and Fourier inversion for the proper terms of a compact
adelic test, using only the canonical trace estimates on the inducing Levis. -/
def ProperTraceStatement : Prop :=
  ∀
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w})
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (_ : ∀ l, CanonicalDiscreteTraceClass (R.P l).r.isCompatible.levi.isConnectedReductive)
    (S : Slice B) (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))
    (labels : Set (Label F G D.hsmooth)) (_ : DistinctLabels labels V) (s : labels)
    (f : CompactTest F G),
    let P := R.terms h s.val L.L V
    let Z := fun (i : R.Pair) (j : labels) p => (piDisc j.val L.L V B P f.integrable p).proper i
    R.Realizes h P.transferOp ∧
    R.Standard (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) ∧
    (∀ i : R.Pair, TraceNormEstimate (Z i) ∧
      AbsoluteTraces (fun j p => operatorTrace (Z i j p))) ∧
    ∃ hk : Integrable (fun g => B.splitTest f.val (g, 0)) S.measure,
      let X := R.fibreOp h S s.val L.L V hk
      (∀ i : R.Pair, IsTraceClass (X i) ∧
        (∫ p, operatorTrace (Z i s p)) = operatorTrace (X i)) ∧
      ∀ T J, R.Realizes h T → R.Standard J →
        let t := fun p => R.mwSum h s.val L.L V f.integrable p T J
        Integrable t ∧
        (∫ p, t p) = ∑ i : R.Pair, ((R.levi i.1).coefficient i.2.val : ℂ) * operatorTrace (X i)

end Langlands.Stabilization.Spectral
