import Langlands.Stabilization.Spectral.ProperFibre
import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum
import Langlands.TraceFormula.Ordinary.Radius

/-! # Separation for a family of counted discrete spectra -/

noncomputable section
set_option autoImplicit false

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

/-- For the full discrete spectra of the main and induced representations with
polynomial counts at every compact open finite level, separate every coefficient
of the fixed-radius sum with the same ambient proper operators. -/
def CountedSeparationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w}) (S : Slice B)
    (C : ArchCartanFrame F G D.hsmooth)
    (_ : CountedDiscreteSpectrum D.hsmooth B.action)
    (_ : ∀ l, CountedDiscreteSpectrum D.hsmooth (characterTwist (R.source h l).ρ B.ξ))
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (_ : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F))
    (K : CompactOpenLevel (awayPoints F G V))
    (_ : K.subgroup.map (awayPoints F G V).subtype = CanonicalSelectedTrace.outside (G := G) L V)
    (pairs : Set (CanonicalInfinitesimalCharacter F G D.hsmooth ×
      (LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ)))
    {J : Type z} (f : J → AdelicGroupPoints F G → ℂ) (_ : ∀ t, IsRestrictedTensor D.hsmooth L V (f t)),
    let label := heckeLabel D.hsmooth V K
    let labels := label '' pairs
    ∀ s : labels,
    let P := R.terms h s.val L V
    let radius := infinitesimalRadius F G D.hsmooth C
    R.Realizes h P.transferOp ∧
    R.Standard (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) ∧
    ∃ (hf : ∀ t, Integrable (f t) Measure.haar)
      (hs : ∀ t, Integrable (fun g => B.splitTest (f t) (g, 0)) S.measure),
      (∀ t (b : ℝ),
        let term := fun i : {a // a ∈ pairs ∧ radius a.1 = b} =>
          coefficient (label i.val) L V B P (hf t) 0
        Summable (fun i => ‖term i‖) ∧ HasSum term (atRadius L V B P (hf t) labels radius b)) ∧
      ∀ j : labels,
        let r := canonicalLabel B.ξ B.continuous_ξ j.val
        let X := fun t => R.fibreOp h S j.val L V (hs t)
        let rem := fun t => ∑ i : R.Pair, ((R.levi i.1).coefficient i.2.val : ℂ) * operatorTrace (X t i)
        (B.ξ = 1 → r = j.val) ∧ (∀ t i, IsTraceClass (X t i)) ∧
        (∀ t T W, R.Realizes h T → R.Standard W →
          (∫ p, R.mwSum h j.val L V (hf t) p T W) = rem t) ∧
        DiscreteTermSeparation (fun t => coefficient j.val L V B P (hf t) 0) rem
          (fun t => integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
            (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
            (SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0)))
            (SelectedFourier.integrable_shift 1
              (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hs t)))
          B.U (levelSelectedParts D.hG D.hsmooth r.ν L V r.c)

end Langlands.Stabilization.Spectral
