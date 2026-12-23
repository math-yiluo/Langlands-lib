import Langlands.Stabilization.Spectral.CountedSeparation
import Langlands.Stabilization.Spectral.ProperFiniteness
import Langlands.Stabilization.Spectral.GeometricSelection
import Langlands.Stabilization.Spectral.AdelicSpectralLabel

/-! # The full family of Hecke characters at fixed radius -/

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

universe u w z

/-- For a proper family with counted spectra, sum over invariant pairs at a
fixed radius and separate each coefficient on the height-zero fibre. -/
def FullSeparationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ),
    Nonempty (Slice B) ∧
    ∃ (h : ProperInputs.{w}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
    letI := m
    letI := n
    ∀ (S : Slice B) (C : ArchCartanFrame F G D.hsmooth)
      (_ : CountedDiscreteSpectrum D.hsmooth B.action)
      (_ : ∀ l, CountedDiscreteSpectrum D.hsmooth (characterTwist (R.source h l).ρ B.ξ))
      (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F)),
    let K := CanonicalSelectedTrace.outside (G := G) L.L V
    (∀ k, B.θ k ∈ K ↔ k ∈ K) → (∀ k ∈ K, B.ω k = 1) →
    ∀ {J : Type z} (f : J → AdelicGroupPoints F G → ℂ)
      (_ : ∀ t, IsRestrictedTensor D.hsmooth L.L V (f t)),
    let label := heckeLabel D.hsmooth V (L.away V)
    let labels := label '' Set.univ
    let pairs := {a | IsInvariantLabel V B.θ B.ω (label a)}
    let radius := infinitesimalRadius F G D.hsmooth C
    ∀ s : labels,
    let P := R.terms h s.val L.L V
    R.Realizes h P.transferOp ∧
    R.Standard (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) ∧
    ∃ (hf : ∀ t, Integrable (f t) Measure.haar)
      (hs : ∀ t, Integrable (fun g => B.splitTest (f t) (g, 0)) S.measure),
      (∀ t, LabelTraceBound labels L.L V B P (hf t) ∧
        (∀ (j : labels) p, Operators.Traceable j.val L.L V B P (piDisc j.val L.L V B P (hf t) p)) ∧
        (∀ j : Label F G D.hsmooth, ¬ IsInvariantLabel V B.θ B.ω j →
          ∀ X, coefficient j L.L V B P (hf t) X = 0) ∧
        ∀ b : ℝ,
          let term := fun i : {a // a ∈ pairs ∧ radius a.1 = b} =>
            coefficient (label i.val) L.L V B P (hf t) 0
          Summable (fun i => ‖term i‖) ∧ HasSum term (atRadius L.L V B P (hf t) labels radius b)) ∧
      (∀ j : Label F G D.hsmooth, IsInvariantLabel V B.θ B.ω j →
        twistImage B.U (mainSpace j L.L V B) = mainSpace j L.L V B ∧
        ∀ i : R.Pair,
          let E := selectedSpan ((selected j L.L V B P).selected i.1)
          twistImage (P.twistOp i) E = E) ∧
      ∀ j : labels,
        let r := canonicalLabel B.ξ B.continuous_ξ j.val
        let X := fun t => R.fibreOp h S j.val L.L V (hs t)
        let rem := fun t => ∑ i : R.Pair, ((R.levi i.1).coefficient i.2.val : ℂ) * operatorTrace (X t i)
        (B.ξ = 1 → r = j.val) ∧ (∀ t i, IsTraceClass (X t i)) ∧
        (∀ t T W, R.Realizes h T → R.Standard W →
          (∫ p, R.mwSum h j.val L.L V (hf t) p T W) = rem t) ∧
        DiscreteTermSeparation (fun t => coefficient j.val L.L V B P (hf t) 0) rem
          (fun t => integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
            (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
            (SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0)))
            (SelectedFourier.integrable_shift 1
              (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hs t)))
          B.U (levelSelectedParts D.hG D.hsmooth r.ν L.L V r.c)

end Langlands.Stabilization.Spectral
