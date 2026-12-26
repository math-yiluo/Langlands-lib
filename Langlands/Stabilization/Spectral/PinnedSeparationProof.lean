import Langlands.Stabilization.Spectral.PinnedSeparation
import Langlands.Stabilization.Spectral.CountedSeparationProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardTermsProof

/-! # Proof of separation for the split pinned general linear group -/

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

private theorem twist_one {M E : Type} [Group M] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Representation ℂ M E) : characterTwist ρ 1 = ρ := by
  ext g x
  simp

set_option maxHeartbeats 10200000 in
/-- The split pinned formula uses the zero-dimensional Fourier parameter. -/
theorem pinnedSeparation : PinnedSeparationStatement.{w,z} := by
  intro heights
  let h : ProperInputs.{w} := ⟨heights, inducedRealization, inducedTransfer, standardTerms⟩
  refine ⟨h, ?_⟩
  intro F _ _ n hn G B S D κ R C R₀ R₁ _ _ L hL V K hK pairs J f htest
    label labels s P radius k
  have hξ : B.ξ = 1 := rfl
  have counts : CountedDiscreteSpectrum D.hsmooth B.action := by
    rw [Datum.action, hξ, twist_one]
    exact R₀
  have induced (l) : CountedDiscreteSpectrum D.hsmooth
      (characterTwist (R.source h l).ρ B.ξ) := by
    rw [show characterTwist (R.source h l).ρ B.ξ = (R.source h l).ρ from twist_one _]
    exact R₁ l
  obtain ⟨hT, hW, hf, hs, hsum, ha⟩ :=
    countedSeparation R h S C counts induced L hL V K hK pairs f htest s
  have hfun (t : J) : (fun g => B.splitTest (f t) (g, 0)) = k t := by
    funext g
    rw [Datum.splitTest_zero, show centralDeterminant B.θa = 2 from Pinned.determinant F n hn]
    simp [k]
  rw [← show (fun t g => B.splitTest (f t) (g, 0)) = k from funext hfun]
  refine ⟨hf, hs, hsum, ?_⟩
  intro j X rem
  obtain ⟨he, htc, hr, hd⟩ := ha j
  have hlabel := he hξ
  rw [hlabel] at hd
  have hz (φ : Heights → ℂ) : (∫ p, φ p) = φ 0 := by
    rw [volume_euclideanSpace_eq_dirac, integral_dirac]
  refine ⟨?_, htc, ?_, ?_⟩
  · intro t
    rw [coefficient_zero, hz]
  · intro t
    have heq := hr t P.transferOp
      (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) hT hW
    rw [hz] at heq
    exact heq
  · have hu : (fun t => SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0))) =
        (fun t g => B.splitTest (f t) (g, 0)) := by
      funext t
      rw [hξ, SelectedFourier.shift_one]
    have hy (t : J) : integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
        (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
        (SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0)))
        (SelectedFourier.integrable_shift 1
          (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hs t)) =
      integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
        (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
        (fun g => B.splitTest (f t) (g, 0)) (hs t) := by
      congr 1
      exact congrFun hu t
    rw [funext hy] at hd
    exact hd

end Langlands.Stabilization.Spectral
