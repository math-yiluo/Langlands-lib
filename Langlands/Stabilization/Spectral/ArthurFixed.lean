import Langlands.Stabilization.Spectral.ArthurSeparation
import Langlands.Stabilization.Spectral.RankOneFixed

/-! # Arthur's ordinary component at a single label -/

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
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w z

/-- At a fixed label, Arthur's order gives the proper part of ordinary
separation assuming only the proper Levi estimates. In relative rank one
the comparison holds without any spectral bounds as hypotheses. -/
def ArthurFixedStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} (e : RealCharacterDual F G ≃L[ℝ] A) {κ : Type w}
    (R : ProperFamily D (ordinaryDatum D.hG e) κ)
    (_ : HasOneSimpleRoot F G ∨
      ∀ l, CanonicalDiscreteTraceClass (R.P l).r.isCompatible.levi.isConnectedReductive),
    ∃ (h : ProperInputs.{w}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
    letI := m
    letI := n
    ∀ (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))
      (s : Label F G D.hsmooth) {J : Type z} (f : J → AdelicGroupPoints F G → ℂ)
      (_ : ∀ t, IsRestrictedTensor D.hsmooth L.L V (f t)),
      let B := ordinaryDatum D.hG e
      let S := ordinaryDatum.normOneSlice D.hG e
      let P := R.terms h s L.L V
      R.Realizes h P.transferOp ∧
      R.Standard (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) ∧
      ∃ (hf : ∀ t, Integrable (f t) Measure.haar) (hs : ∀ t, Integrable (f t) S.measure),
        (∀ t, IntegrableTraces s L.L V B P (hf t)) ∧
        (∀ t i, IsTraceClass (R.fibreOp h S s L.L V (hs t) i) ∧
          IsTraceClass (R.arthurOp h S s L.L V (hs t) i) ∧
          operatorTrace (R.arthurOp h S s L.L V (hs t) i) =
            operatorTrace (R.fibreOp h S s L.L V (hs t) i)) ∧
        (∀ t, R.arthurSum h S s L.L V (hs t) = R.orbitSum h S s L.L V (hs t)) ∧
        (∀ t T W, R.Realizes h T → R.Standard W →
          let g := fun p => R.mwSum h s L.L V (hf t) p T W
          Integrable g ∧ (∫ p, g p) = R.arthurSum h S s L.L V (hs t)) ∧
        DiscreteTermSeparation (fun t => coefficient s L.L V B P (hf t) 0)
          (fun t => R.arthurSum h S s L.L V (hs t))
          (fun t => integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
            (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
            (f t) (hs t))
          (LinearIsometryEquiv.refl ℂ _) (levelSelectedParts D.hG D.hsmooth s.ν L.L V s.c)

end Langlands.Stabilization.Spectral
