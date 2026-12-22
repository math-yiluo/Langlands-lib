import Langlands.Stabilization.Spectral.CountedSeparation
import Langlands.Stabilization.Spectral.PinnedDatum

/-! # Separation for the pinned twist of the split general linear group -/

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

universe w z

open Pinned

set_option maxHeartbeats 2000000 in
/-- Simultaneous pinned separation for restricted tensors. The common central
factor is absorbed in the test on the full group. -/
def PinnedSeparationStatement : Prop :=
  LeviHeightActionStatement → ∃ h : ProperInputs.{w},
  ∀ {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 0 < n),
    let G := Pinned.group F n
    let B := datum F n hn
    let S := slice F n hn
    ∀ {D : InductionData F G} {κ : Type w}
      (R : ProperFamily D B κ) (C : ArchCartanFrame F G D.hsmooth)
      (_ : CountedDiscreteSpectrum D.hsmooth
        (canonicalL2RightAction F G centralSplitTorusCharacter D.hG))
      (_ : ∀ l, CountedDiscreteSpectrum D.hsmooth (R.source h l).ρ)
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
      let k := fun t g => (2 : ℂ)⁻¹ * f t g
      ∃ (hf : ∀ t, Integrable (f t) Measure.haar) (hk : ∀ t, Integrable (k t) Measure.haar),
        (∀ t (b : ℝ),
          let term := fun i : {a // a ∈ pairs ∧ radius a.1 = b} =>
            coefficient (label i.val) L V B P (hf t) 0
          Summable (fun i => ‖term i‖) ∧ HasSum term (atRadius L V B P (hf t) labels radius b)) ∧
        ∀ j : labels,
          let X := fun t => R.fibreOp h S j.val L V (hk t)
          let rem := fun t => ∑ i : R.Pair,
            ((R.levi i.1).coefficient i.2.val : ℂ) * operatorTrace (X t i)
          (∀ t, coefficient j.val L V B P (hf t) 0 =
            Operators.trace j.val L V B P (piDisc j.val L V B P (hf t) 0)) ∧
          (∀ t i, IsTraceClass (X t i)) ∧
          (∀ t, R.mwSum h j.val L V (hf t) 0 P.transferOp
            (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) = rem t) ∧
          DiscreteTermSeparation (fun t => coefficient j.val L V B P (hf t) 0) rem
            (fun t => integratedOperator Measure.haar (norm_canonicalL2RightAction D.hG)
              (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
              (k t) (hk t))
            (Pinned.twist F n) (levelSelectedParts D.hG D.hsmooth j.val.ν L V j.val.c)

end Langlands.Stabilization.Spectral
