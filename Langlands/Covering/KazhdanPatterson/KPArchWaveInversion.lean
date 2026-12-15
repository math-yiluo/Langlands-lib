import Langlands.Covering.KazhdanPatterson.KPArchWaveCorrelation
import Mathlib.Analysis.Fourier.Inversion

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical ComplexConjugate Matrix.Norms.Operator Pointwise
open scoped FourierTransform Real

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary

section Average
variable {G U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [TopologicalSpace U] [T2Space U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  (ρ : Measure U) [IsFiniteMeasure ρ] (j : U → G) (hk : Continuous j)
  (f : G → ℂ) (hc : Continuous f) (hf : HasCompactSupport f)

omit [T2Space U] in
include hk hc hf in
private theorem average_regular :
    Continuous (fun g => ∫ k, f ((j k)⁻¹ * g) ∂ρ) ∧
      HasCompactSupport (fun g => ∫ k, f ((j k)⁻¹ * g) ∂ρ) := by
  constructor
  · have hh : Continuous (uncurry fun (g : G) (k : U) => f ((j k)⁻¹ * g)) := by
      unfold uncurry
      fun_prop
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := ρ) hh isCompact_univ)
  · apply HasCompactSupport.of_support_subset_isCompact ((isCompact_range hk).mul hf.isCompact)
    intro g hg
    by_contra hn
    apply hg
    refine (integral_congr_ae (ae_of_all _ ?_)).trans (integral_zero U ℂ)
    intro k
    by_contra h
    exact hn ⟨_, mem_range_self k, _, subset_tsupport _ h, mul_inv_cancel_left _ _⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

omit [T2Space G] in
include hk hc hf in
private theorem average_integral {ψ : G → ℂ} (hψ : Continuous ψ) :
    (∫ g, (∫ k, f ((j k)⁻¹ * g) ∂ρ) * ψ g ∂μ) =
      ∫ g, f g * (∫ k, ψ (j k * g) ∂ρ) ∂μ := by
  let F := fun (k : U) (g : G) => f ((j k)⁻¹ * g) * ψ g
  let J := fun (k : U) (g : G) => f g * ψ (j k * g)
  have hi : Integrable (uncurry F) (ρ.prod μ) := by
    have ht : Continuous (uncurry F) := by unfold F uncurry; fun_prop
    apply ht.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ.prod ((isCompact_range hk).mul hf.isCompact)) ?_
    rintro ⟨k,g⟩ h
    change f ((j k)⁻¹ * g) * ψ g ≠ 0 at h
    exact ⟨mem_univ _, _, mem_range_self k, _, subset_tsupport _ (left_ne_zero_of_mul h),
      mul_inv_cancel_left _ _⟩
  have hj : Integrable (uncurry J) (ρ.prod μ) := by
    have ht : Continuous (uncurry J) := by unfold J uncurry; fun_prop
    apply ht.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hf.isCompact) ?_
    rintro ⟨k,g⟩ h
    change f g * ψ (j k * g) ≠ 0 at h
    exact ⟨mem_univ _, subset_tsupport _ (left_ne_zero_of_mul h)⟩
  simp only [← integral_mul_const, ← integral_const_mul]
  refine (integral_integral_swap hi).symm.trans (Eq.trans ?_ (integral_integral_swap hj))
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  change (∫ g, F k g ∂μ) = ∫ g, J k g ∂μ
  rw [← integral_mul_left_eq_self (F k) (j k)]
  simp only [F, inv_mul_cancel_left, J]

end Average

variable {K : Type*} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

local notation "G" => InfiniteAdelicGL K 2
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "Test" => SmoothCompactKernel K 2
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2

private local instance : LocallyCompactSpace G := by
  let : LocallyCompactSpace (ArchimedeanMatrix K 2) := inferInstanceAs
    (LocallyCompactSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  let : LocallyCompactSpace (ArchimedeanGL K 2) :=
    (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K 2)).locallyCompactSpace
  exact (archimedeanGLCoordinates K 2).toHomeomorph.isOpenEmbedding.locallyCompactSpace

/-- Left compact average in the chosen factor. -/
def leftAverage (f : Test) (g : G) : ℂ :=
  ∫ k, f.val.val ((compact P k)⁻¹ * g) ∂unitaryLaw P

/-- Height density with the square root of the modulus incorporated. -/
def abel (f : Test) (t : ℝ) : ℂ :=
  kpHeightDensity μ (H P) (diagonal P) (leftAverage P f) t * (Real.exp (t / 2) : ℂ)

omit [MeasurableSpace G] [BorelSpace G] in
private theorem leftAverage_regular (f : Test) :
    Continuous (leftAverage P f) ∧ HasCompactSupport (leftAverage P f) :=
  average_regular (unitaryLaw P) (compact P) (continuous_compact P) _
    (ArchimedeanGL.continuous K 2 f.val) f.property

theorem abel_regular (f : Test) : Continuous (abel P μ f) ∧ HasCompactSupport (abel P μ f) := by
  obtain ⟨hc, hf⟩ := leftAverage_regular P f
  have hd := continuous_kpHeightDensity μ (H P) (diagonal P) (continuous_H P)
    (continuous_diagonal P) (f := fun _ : Unit => leftAverage P f) (hc.comp continuous_snd)
    hf.isCompact (fun _ => subset_tsupport _)
  constructor
  · exact (hd.comp (continuous_const (y := ()) |>.prodMk continuous_id)).mul
      (show Continuous (fun t : ℝ => (Real.exp (t / 2) : ℂ)) by fun_prop)
  · apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image (continuous_H P))
    intro t ht
    by_contra hn
    apply ht
    rw [abel, kpHeightDensity_eq_zero μ (H P) (diagonal P) (H_diagonal P)
      (subset_tsupport _) hn, zero_mul]

private theorem haar_sfinite {B : Type*} [Group B] [TopologicalSpace B]
    [LocallyCompactSpace B] [SecondCountableTopology B] [MeasurableSpace B]
    (ν : Measure B) [ν.IsHaarMeasure] : SFinite ν := by infer_instance

theorem abel_integral (f : Test) {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    (∫ t, abel P μ f t * ψ t) = ∫ g, f.val.val g *
      (∫ k, (Real.exp (H P (compact P k * g) / 2) : ℂ) * ψ (H P (compact P k * g)) ∂unitaryLaw P) ∂μ := by
  obtain ⟨hc, hf⟩ := leftAverage_regular P f
  have : SFinite μ := haar_sfinite μ
  have hw : Continuous (fun t : ℝ => (Real.exp (t / 2) : ℂ) * ψ t) := by fun_prop
  simp only [abel, mul_assoc]
  rw [integral_kpHeightDensity_mul μ (H P) (diagonal P) (continuous_H P)
    (continuous_diagonal P) (H_diagonal P) hc hf hw]
  unfold leftAverage
  exact average_integral (unitaryLaw P) (compact P) (continuous_compact P) _
    (ArchimedeanGL.continuous K 2 f.val) f.property μ (hw.comp (continuous_H P))

theorem fourier_abel (f : Test) : 𝓕 (abel P μ f) = sphericalTransform P μ f := by
  funext s
  rw [Real.fourier_eq']
  simp only [smul_eq_mul, mul_comm _ (abel P μ f _), sphericalTransform, spherical, kpHeightSection]
  exact abel_integral P μ f (ψ := fun t =>
    Complex.exp ((↑(-2 * π * inner ℝ t s) : ℂ) * Complex.I)) (by fun_prop)

/-- Inversion at zero for the correlation test. -/
theorem abel_correlation_zero (f : Test) :
    abel P μ (correlation μ f) 0 = placeMass P μ (unitaryLaw P) f := by
  obtain ⟨hc, hf⟩ := abel_regular P μ (correlation μ f)
  have ht := integral_sphericalTransform_correlation P μ f
  rw [← fourier_abel] at ht
  rw [← (hc.integrable_of_hasCompactSupport hf).fourierInv_fourier_eq ht.1
    (hc.continuousAt (x := 0)), Real.fourierInv_eq']
  simpa using ht.2

end Langlands.KazhdanPatterson.KPArchRadial
