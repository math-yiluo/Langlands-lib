import Langlands.Endoscopy.TateRecoveryStatement
import Langlands.Endoscopy.TateRecoveryTranslation
import Langlands.Endoscopy.TateRecoveryPadicZeta
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.ScalarFourierClosureProof
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.LocallyProfiniteProof

/-! # The translated Tate integral as a Fourier transform -/

open MeasureTheory
open scoped NNReal Topology
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.TateRecovery

universe u

section

variable {F : Type u} [Field F] [TopologicalSpace F]

private theorem SupportedAway.of_vanishing {f g : F → ℂ} (hf : SupportedAway f)
    (h : ∀ x, f x = 0 → g x = 0) : SupportedAway g := by
  have hsub : tsupport g ⊆ tsupport f := closure_mono fun x hx => mt (h x) hx
  exact ⟨hf.1.isCompact.of_isClosed_subset (isClosed_tsupport g) hsub, fun h₀ => hf.2 (hsub h₀)⟩

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

private theorem tateIntegrand_locallyConstant {f : F → ℂ} (hf : IsLocallyConstant f)
    (χ : Quasicharacter F) (s : ℂ) : IsLocallyConstant (tateIntegrand f χ s) := by
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  have : NonarchimedeanGroup Fˣ := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨H, hH⟩
  have hχ := RankinSelberg.isLocallyConstant_of_continuous_complex_character
    χ.toMonoidHom χ.continuous
  have hpow : IsLocallyConstant (fun x : Fˣ => absPower x s) :=
    (Plancherel.fieldNormUnits_isLocallyConstant F).comp
      (fun r : ℝ≥0ˣ => Complex.exp (s * (Real.log ((r : ℝ≥0) : ℝ) : ℂ)))
  exact ((hf.comp_continuous Units.continuous_val).mul hχ).mul hpow

variable [MeasurableSpace F] [BorelSpace F]
  (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
  (φ : SchwartzBruhat F) (χ : Quasicharacter F) (s : ℂ)

/-- On the units the auxiliary function is the Tate integrand with exponent `-s`. -/
theorem auxiliary_coe (x : Fˣ) : auxiliary ψ μ φ χ s x =
    tateIntegrand (fourierTransform ψ μ φ) χ⁻¹ (-s) x := by
  simp [auxiliary, x.ne_zero]

private theorem auxiliary_test (hf : IsLocallyConstant (fourierTransform ψ μ φ))
    (ha : SupportedAway (fourierTransform ψ μ φ)) :
    auxiliary ψ μ φ χ s ∈ schwartzBruhatSubmodule F ∧ SupportedAway (auxiliary ψ μ φ χ s) := by
  have hs : SupportedAway (auxiliary ψ μ φ χ s) := by
    apply ha.of_vanishing
    intro x hx
    by_cases h : x = 0
    · simp [h, auxiliary]
    · simp [auxiliary, h, tateIntegrand, hx]
  refine ⟨⟨(IsLocallyConstant.iff_eventually_eq _).mpr ?_, hs.1⟩, hs⟩
  intro x
  by_cases hx : x = 0
  · subst x
    rw [image_eq_zero_of_notMem_tsupport hs.2]
    exact notMem_tsupport_iff_eventuallyEq.mp hs.2
  · obtain ⟨u, rfl⟩ : ∃ u : Fˣ, (u : F) = x := ⟨Units.mk0 x hx, rfl⟩
    rw [← IsOpenUnits.isOpenEmbedding_unitsVal.map_nhds_eq u, Filter.eventually_map]
    simp only [auxiliary_coe]
    exact (tateIntegrand_locallyConstant hf χ⁻¹ (-s)).eventually_eq u

private theorem translatedZeta_comparison [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (b : F) :
    (Integrable (tateIntegrand (fourierIntegral ψ μ (translate φ b)) χ⁻¹ (1 - s))
      (multiplicativeMeasure μ) ↔
      Integrable (fun x => ψ.complex (x * -b) * auxiliary ψ μ φ χ s x) μ.measure) ∧
    translatedZeta ψ μ φ χ s b = fourierIntegral ψ μ (auxiliary ψ μ φ χ s) (-b) := by
  apply tateIntegral_to_additive μ (fourierIntegral ψ μ (translate φ b)) χ⁻¹ (1 - s)
    (fun x => ψ.complex (x * -b) * auxiliary ψ μ φ χ s x)
  · simp [auxiliary]
  · intro x
    rw [auxiliary_coe, sub_right_comm (1 : ℂ) s 1, sub_self, zero_sub]
    unfold tateIntegrand
    rw [((translation F ψ μ φ b).2 x).2, mul_comm (x : F) (-b)]
    ac_rfl

end

/-- The translated Tate integral for every complex `s` is the reflection of the
Fourier transform of the auxiliary test function, with both integrals convergent. -/
theorem zetaFourier (F : Type u) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [TotallyDisconnectedSpace F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (φ : SchwartzBruhat F) (χ : Quasicharacter F) (s : ℂ) :
    ZetaFourierStatement F ψ μ φ χ s := by
  intro hself _hχ ha Φ
  have hclosed (f : SchwartzBruhat F) : fourierIntegral ψ μ f ∈ schwartzBruhatSubmodule F := by
    obtain ⟨g, hg⟩ := (scalarFourierClosure F ψ μ hself).2 f
    rw [← (show (g : F → ℂ) = fourierIntegral ψ μ f from funext hg)]
    exact g.2
  obtain ⟨hΦ, haway⟩ := auxiliary_test ψ μ φ χ s (hclosed φ).1 ha
  have hZ : translatedZeta ψ μ φ χ s = fun b => fourierIntegral ψ μ Φ (-b) :=
    funext fun b => (translatedZeta_comparison ψ μ φ χ s b).2
  refine ⟨hΦ, haway, hΦ.1.continuous.integrable_of_hasCompactSupport hΦ.2, ?_, ?_⟩
  · rw [hZ]
    have hft := hclosed ⟨Φ, hΦ⟩
    exact ⟨hft.1.comp_continuous continuous_neg, hft.2.comp_homeomorph (Homeomorph.neg F)⟩
  · intro b
    obtain ⟨ht, hphase⟩ := translation F ψ μ φ b
    have hi := fourierIntegrand_integrable ψ μ ⟨Φ, hΦ⟩ (-b)
    obtain ⟨hconv, heq⟩ := translatedZeta_comparison ψ μ φ χ s b
    refine ⟨hclosed ⟨translate φ b, ht⟩, ha.of_vanishing ?_, hconv.mpr hi, hi, heq⟩
    intro x hx
    rw [(hphase x).2, hx, zero_mul]

end Langlands.Endoscopy.TateRecovery
