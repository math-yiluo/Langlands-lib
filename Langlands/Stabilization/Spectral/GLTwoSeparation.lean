import Langlands.Stabilization.Spectral.PinnedSeparation
import Langlands.Stabilization.Spectral.GLTwoCoefficient
import Langlands.Stabilization.Spectral.OrdinarySeparation

/-! # The single proper trace for the two twists of rational GL₂ -/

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

universe z

local notation "G₂" => GLTwo.G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ G₂
local notation "w" => GLTwoTransfer.exchange

set_option maxHeartbeats 3000000 in
/-- One exchange pair suffices for all the selected coefficients. The scalar `c`
normalizes the test on the height-zero slice. -/
def GLTwoSelected (b : GLTwoBorels) (h : ProperInputs.{0})
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (B : Datum b.D.hG A) (S : Slice B) (c : ℂ) : Prop :=
  ∃ (R : ProperFamily b.D B Unit) (i : R.Pair) (fin : ∀ l, Fintype (RegularClass (R.levi l))),
    letI := fin
    (R.levi i.1).MF = parabolicLeviRationalImage ℚ b.X.p b.X.l ∧
    (∀ j : R.Pair, j = i) ∧
    (∃ hw : w ∈ twistedNormalizer Γ (R.levi i.1).MF B.θ, i.2.val = ⟦⟨w, hw⟩⟧) ∧
    (R.levi i.1).coefficient i.2.val = 1 / 4 ∧
    ∀ (C : ArchCartanFrame ℚ G₂ b.D.hsmooth)
      (_ : CountedDiscreteSpectrum b.D.hsmooth
        (canonicalL2RightAction ℚ G₂ centralSplitTorusCharacter b.D.hG))
      (_ : ∀ l, CountedDiscreteSpectrum b.D.hsmooth (R.source h l).ρ)
      (L : ∀ v : Langlands.Global.FinitePlace ℚ, OpenSubgroup (PlaceGroupPoints ℚ G₂ (.inr v)))
      (_ : IsRestrictedLevel (G := G₂) L) (V : Finset (Langlands.Global.FinitePlace ℚ))
      (K : CompactOpenLevel (awayPoints ℚ G₂ V))
      (_ : K.subgroup.map (awayPoints ℚ G₂ V).subtype = CanonicalSelectedTrace.outside (G := G₂) L V)
      (pairs : Set (CanonicalInfinitesimalCharacter ℚ G₂ b.D.hsmooth ×
        (LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ)))
      {J : Type z} (f : J → AdelicGroupPoints ℚ G₂ → ℂ) (_ : ∀ t, IsRestrictedTensor b.D.hsmooth L V (f t)),
      let label := heckeLabel b.D.hsmooth V K
      let labels := label '' pairs
      ∀ s : labels,
      let P := R.terms h s.val L V
      let radius := infinitesimalRadius ℚ G₂ b.D.hsmooth C
      let k := fun t g => c * f t g
      R.Realizes h P.transferOp ∧
      R.Standard (fun a => (P.intertwiningOp a : (R.Q a).Space →L[ℂ] (R.P a.1).Space)) ∧
      ∃ (hf : ∀ t, Integrable (f t) Measure.haar) (hk : ∀ t, Integrable (k t) S.measure),
        (∀ t (r : ℝ),
          let term := fun a : {a // a ∈ pairs ∧ radius a.1 = r} =>
            coefficient (label a.val) L V B P (hf t) 0
          Summable (fun a => ‖term a‖) ∧ HasSum term (atRadius L V B P (hf t) labels radius r)) ∧
        ∀ j : labels,
          let X := fun t => R.fibreOp h S j.val L V (hk t) i
          let rem := fun t => (1 / 4 : ℂ) * operatorTrace (X t)
          (∀ t, IsTraceClass (X t)) ∧
          (∀ t T W, R.Realizes h T → R.Standard W →
            (∫ p, R.mwSum h j.val L V (hf t) p T W) = rem t) ∧
          DiscreteTermSeparation (fun t => coefficient j.val L V B P (hf t) 0) rem
            (fun t => integratedOperator S.measure (norm_canonicalL2RightAction b.D.hG)
              (fun x => (continuous_canonicalL2RightAction_orbit b.D.hG x).aestronglyMeasurable)
              (k t) (hk t))
            B.U (levelSelectedParts b.D.hG b.D.hsmooth j.val.ν L V j.val.c)

/-- The ordinary and pinned formulas use the same measured Borels. -/
def GLTwoSeparationStatement : Prop :=
  ∃ (b : GLTwoBorels) (h : ProperInputs.{0}),
    GLTwoSelected.{z} b h (Pinned.datum ℚ 2 (by decide)) (Pinned.slice ℚ 2 (by decide)) (2 : ℂ)⁻¹ ∧
    ∀ e : RealCharacterDual ℚ G₂ ≃L[ℝ] ℝ,
      GLTwoSelected.{z} b h (ordinaryDatum b.D.hG e) (ordinaryDatum.normOneSlice b.D.hG e) 1

end Langlands.Stabilization.Spectral
