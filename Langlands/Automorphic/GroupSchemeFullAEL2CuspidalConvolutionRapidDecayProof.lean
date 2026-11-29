import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalConvolutionRapidDecayStatement
import Langlands.Automorphic.GroupSchemeCuspidalConvolutionCompact
import Langlands.Automorphic.GroupSchemeQuotientL2SmoothRepresentativeProof

/-! # Rapid decay of smooth cuspidal convolutions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme RepresentationGrowth

set_option maxHeartbeats 1000000 in
/-- A single norm-one cover works for every derivative of every smooth
convolution output on the original full cuspidal space. -/
theorem groupSchemeFullAEL2CuspidalConvolutionRapidDecay :
    GroupSchemeFullAEL2CuspidalConvolutionRapidDecayStatement.{u} := by
  intro F _ _ G _ _ hPD hG T i hi _ I _ e hc _ n ρ hn hρ
  dsimp only
  let A := AdelicGroupPoints F G
  let Q := PositiveRationalQuotient F G T i
  let S := fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
  let μG : Measure A := Measure.haar
  let μQ := positiveRationalQuotientHaarMeasure F G T i
  let mk := LeftCosetSpace.mk (positiveRationalSubgroup F G T i)
  let hsmooth := hG.smoothDimension_spec
  obtain ⟨Ω, hΩ, hCover, hDecay⟩ := adelicNormOneCuspidalRapidDecay hsmooth ρ hG hn
  obtain ⟨R, hGrowth⟩ := positiveQuotientLpSmoothing_globalGrowth T i hi I e hc hG hsmooth ρ hn hρ
  have hSmoothRep (f : A → ℂ) (hf : Integrable f μG) (htest : IsAdelicTestFunction F G f)
      (φ : S) :=
    groupSchemeQuotientL2SmoothRepresentative F G T i hi I e hc _ hsmooth f hf htest φ.val
  have hCuspDecay (f : A → ℂ) (hf : Integrable f μG) (htest : IsAdelicTestFunction F G f)
      (φ : S) (m : ℕ) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Ω,
        ‖positiveQuotientLpSmoothing T i f φ.val x‖ * adelicHeight F G ρ x ^ m ≤ B := by
    let ψ := positiveQuotientLpSmoothing T i f φ.val
    let output := fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc μG f hf φ
    have hs := hSmoothRep f hf htest φ
    obtain ⟨v, hv, hvAE⟩ := hs.2.2.2
    have hOutputAE : (output.val : Q → ℂ) =ᵐ[μQ] v := by
      rwa [fullAEL2CuspidalIntegratedAction_val]
    have hCusp := (groupSchemeFullAEL2ContinuousCuspidality F G hPD hG T i hi I e hc v
      output.val hOutputAE).mp output.property
    have hProper : HasZeroProperParabolicConstantTerms ψ := by
      have hEval : evaluate F G (positiveQuotientContinuousPullback F G T i v) = ψ := funext hv
      rw [← hEval]
      exact hasZeroProperParabolicConstantTerms_of_normalized hPD hG _ hCusp
    have hInvariant : IsLeftInvariantUnder F G (rationalSubgroup F G) ψ := fun r hr x =>
      positiveQuotientLpSmoothing_invariant T i f φ.val
        ⟨r, rationalSubgroup_le_positiveRationalSubgroup F G T i hr⟩ x
    apply hDecay ψ hs.2.1 hInvariant hProper (R : ℝ) (Nat.cast_nonneg _) _ m
    intro s
    obtain ⟨C, hC, hBound⟩ := (hGrowth f htest).2 s
    refine ⟨C * ‖φ.val‖, mul_nonneg hC (norm_nonneg _), fun x => ?_⟩
    rw [Real.rpow_natCast, mul_right_comm C]
    exact hBound φ.val x
  refine ⟨Ω, hΩ, hCover, fun f hf htest φ => ?_⟩
  have hs := hSmoothRep f hf htest φ
  obtain ⟨v, hv, hvAE⟩ := hs.2.2.2
  refine ⟨v, hs.2.1, hv, ?_, fun s m => ?_⟩
  · rwa [fullAEL2CuspidalIntegratedAction_val]
  obtain ⟨hk, _, hWord⟩ := hs.2.2.1 s
  let k := s.foldr (rightConvolutionKernelDerivative hsmooth) f
  have hkI : Integrable k μG := hk.1.1.integrable_of_hasCompactSupport hk.2.1
  rw [hWord]
  exact hCuspDecay k hkI hk φ m

end Langlands.Automorphic.GroupSchemeFunctions
