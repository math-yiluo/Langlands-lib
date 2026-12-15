import Langlands.Covering.KazhdanPatterson.KPArchWaveAverage

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical ComplexConjugate Matrix.Norms.Operator Pointwise

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary

section Averaging

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure G) [μ.IsHaarMeasure] (ρ : Measure X) [IsFiniteMeasure ρ]

private theorem pair_average (b : X → G → ℂ) (S : G → ℂ) (hb : Continuous (uncurry b))
    (hs : ∀ a g, (∫ x, conj (b x a) * b x (a * g) ∂ρ) = S g)
    (f : G → ℂ) (hc : Continuous f) (hf : HasCompactSupport f) :
    (∫ g, (∫ a, star (f a) * f (a * g) ∂μ) * S g ∂μ) =
      ∫ x, ((‖∫ a, f a * b x a ∂μ‖ ^ 2 : ℝ) : ℂ) ∂ρ := by
  let F : X → G × G → ℂ := fun x z =>
    (conj (f z.1) * f (z.1 * z.2)) * (conj (b x z.1) * b x (z.1 * z.2))
  have hF : Continuous (uncurry F) := by
    have hb' : Continuous (fun z : X × G => b z.1 z.2) := hb
    unfold F uncurry
    exact ((hc.comp continuous_snd.fst).star.mul (hc.comp (continuous_snd.fst.mul continuous_snd.snd))).mul
      ((hb'.comp (continuous_fst.prodMk continuous_snd.fst)).star.mul
        (hb'.comp (continuous_fst.prodMk (continuous_snd.fst.mul continuous_snd.snd))))
  have hsup (x : X) : support (F x) ⊆ tsupport f ×ˢ ((tsupport f)⁻¹ * tsupport f) := by
    intro z hz
    have ha : f z.1 ≠ 0 := fun h => hz (by simp [F, h])
    have hg : f (z.1 * z.2) ≠ 0 := fun h => hz (by simp [F, h])
    exact ⟨subset_tsupport _ ha, z.1⁻¹, inv_mem_inv.mpr (subset_tsupport _ ha),
      z.1 * z.2, subset_tsupport _ hg, inv_mul_cancel_left _ _⟩
  have ht := hf.isCompact.prod (hf.isCompact.inv.mul hf.isCompact)
  have hi : Integrable (uncurry F) (ρ.prod (μ.prod μ)) := by
    apply hF.integrable_of_hasCompactSupport
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod ht)
      (fun z hz => ⟨mem_univ _, hsup z.1 hz⟩)
  have hi' (x : X) : Integrable (F x) (μ.prod μ) :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact ht (hsup x))
  calc
    _ = ∫ z, ∫ x, F x z ∂ρ ∂μ.prod μ := by
      rw [integral_prod_symm (fun z => ∫ x, F x z ∂ρ) hi.integral_prod_right]
      apply integral_congr_ae
      filter_upwards with g
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with a
      simp only [F, integral_const_mul, hs]
      rfl
    _ = ∫ x, ∫ z, F x z ∂μ.prod μ ∂ρ := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_prod _ (hi' x), Complex.ofReal_pow, ← Complex.conj_mul', ← integral_conj,
        ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with a
      rw [← integral_const_mul, ← integral_mul_left_eq_self
        (fun g => conj (f a * b x a) * (f g * b x g)) a]
      apply integral_congr_ae
      filter_upwards with g
      simp only [F, map_mul]
      ring

end Averaging

variable {K : Type*} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

local notation "G" => InfiniteAdelicGL K 2
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "B" => kpHeightSection (compact P) (H P)
local notation "Test" => SmoothCompactKernel K 2

/-- Spherical transform at the chosen infinite place. -/
def sphericalTransform (f : Test) (s : ℝ) : ℂ := ∫ g, f.val.val g * spherical P s g ∂μ

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2

private local instance : LocallyCompactSpace G := by
  let : LocallyCompactSpace (ArchimedeanMatrix K 2) := inferInstanceAs
    (LocallyCompactSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  let : LocallyCompactSpace (ArchimedeanGL K 2) :=
    (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K 2)).locallyCompactSpace
  exact (archimedeanGLCoordinates K 2).toHomeomorph.isOpenEmbedding.locallyCompactSpace

theorem sphericalTransform_correlation (f : Test) (s : ℝ) :
    sphericalTransform P μ (correlation μ f) s =
      ∫ k, ((‖kpArchTransform μ B f (k, s)‖ ^ 2 : ℝ) : ℂ) ∂unitaryLaw P := by
  simp only [sphericalTransform, correlation_apply]
  refine pair_average μ (unitaryLaw P) (fun k g => B (k, s) g) (spherical P s) ?_
    (spherical_pair P s) _ (ArchimedeanGL.continuous K 2 f.val) f.property
  have hk := continuous_compact P
  have hH := continuous_H P
  unfold uncurry kpHeightSection
  fun_prop

theorem integral_sphericalTransform_correlation (f : Test) :
    Integrable (sphericalTransform P μ (correlation μ f)) ∧
    (∫ s, sphericalTransform P μ (correlation μ f) s) = placeMass P μ (unitaryLaw P) f := by
  have hi := (kpHeightSection_plancherel μ (compact P) (H P) (diagonal P) (unitaryLaw P)
    (continuous_compact P) (continuous_H P) (continuous_diagonal P) (H_diagonal P) f).1
  rw [funext (sphericalTransform_correlation P μ f)]
  have hi' : Integrable (fun z => ((‖kpArchTransform μ B f z‖ ^ 2 : ℝ) : ℂ))
      ((unitaryLaw P).prod volume) := hi.ofReal
  refine ⟨hi'.integral_prod_right, ?_⟩
  rw [placeMass, kpArchSpectralMass, ← integral_complex_ofReal, integral_prod_symm _ hi']

end Langlands.KazhdanPatterson.KPArchRadial
