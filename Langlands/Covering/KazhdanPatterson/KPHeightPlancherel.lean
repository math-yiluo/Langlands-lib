import Langlands.Covering.KazhdanPatterson.KPHeightDensity
import Langlands.Analysis.CoordinatePlancherel

noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped FourierTransform Real

namespace Langlands.KazhdanPatterson

private theorem fourier_sq {f : ℝ → ℂ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Integrable (fun s => ‖𝓕 f s‖ ^ 2) ∧ (∫ s, ‖𝓕 f s‖ ^ 2) = ∫ t, ‖f t‖ ^ 2 := by
  have h₂ : MemLp f 2 := hf.memLp_of_hasCompactSupport hk
  have he := Langlands.Analysis.ae_fourier_toLp_eq (hf.integrable_of_hasCompactSupport hk) h₂
  have h' : MemLp (𝓕 f) 2 := (memLp_congr_ae he).mp (Lp.memLp _)
  refine ⟨(memLp_two_iff_integrable_sq_norm h'.aestronglyMeasurable).mp h', ?_⟩
  have heq := Lp.inner_fourier_eq (h₂.toLp f) (h₂.toLp f)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at heq
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  refine Eq.trans ?_ (heq.trans ?_) <;> apply integral_congr_ae
  · filter_upwards [he] with s hs
    simp only [hs, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  · filter_upwards [h₂.coeFn_toLp] with s hs
    simp only [hs, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ] (H : G → ℝ) (a : ℝ → G)

/-- Fourier transform in a real height for a parametrized test. -/
def kpHeightFourier (f : X → G → ℂ) (p : X × ℝ) : ℂ :=
  ∫ g, f p.1 g * Complex.exp ((↑(-2 * π * inner ℝ (H g) p.2) : ℂ) * Complex.I) ∂μ

variable [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]

/-- Plancherel in the height variable, integrated over a compact family. -/
theorem kpHeightFourier_plancherel (hH : Continuous H) (ha : Continuous a)
    (hs : ∀ t g, H (a t * g) = t + H g) {f : X → G → ℂ} (hf : Continuous (uncurry f))
    {S : Set G} (hS : IsCompact S) (hfS : ∀ x, support (f x) ⊆ S) :
    Integrable (fun p => ‖kpHeightFourier μ H f p‖ ^ 2) (ρ.prod volume) ∧
      (∫ p, ‖kpHeightFourier μ H f p‖ ^ 2 ∂ρ.prod volume) =
        ∫ p : X × ℝ, ‖kpHeightDensity μ H a (f p.1) p.2‖ ^ 2 ∂ρ.prod volume := by
  let D := fun (x : X) => kpHeightDensity μ H a (f x)
  have hd : Continuous (uncurry D) := continuous_kpHeightDensity μ H a hH ha hf hS hfS
  have hds (x : X) : support (D x) ⊆ H '' S := by
    intro t ht
    exact Classical.byContradiction fun hn => ht (kpHeightDensity_eq_zero μ H a hs (hfS x) hn)
  have hdk : HasCompactSupport (uncurry D) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod (hS.image hH)) ?_
    exact fun p hp => ⟨mem_univ _, hds p.1 hp⟩
  have hi : Integrable (fun p : X × ℝ => ‖D p.1 p.2‖ ^ 2) (ρ.prod volume) :=
    (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp (hd.memLp_of_hasCompactSupport hdk)
  have he (x : X) (s : ℝ) : kpHeightFourier μ H f (x, s) = 𝓕 (D x) s := by
    rw [Real.fourier_eq']
    have hc : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    have hk : HasCompactSupport (f x) := HasCompactSupport.of_support_subset_isCompact hS (hfS x)
    simp only [smul_eq_mul, mul_comm _ (D x _)]
    exact (integral_kpHeightDensity_mul μ H a hH ha hs hc hk
      (ψ := fun t => Complex.exp ((↑(-2 * π * inner ℝ t s) : ℂ) * Complex.I)) (by fun_prop)).symm
  have hpl (x : X) : Integrable (fun s => ‖kpHeightFourier μ H f (x, s)‖ ^ 2) ∧
      (∫ s, ‖kpHeightFourier μ H f (x, s)‖ ^ 2) = ∫ t, ‖D x t‖ ^ 2 := by
    simp_rw [he]
    exact fourier_sq (hd.comp (continuous_const.prodMk continuous_id))
      (HasCompactSupport.of_support_subset_isCompact (hS.image hH) (hds x))
  have hm : StronglyMeasurable (kpHeightFourier μ H f) := by
    apply StronglyMeasurable.integral_prod_right (ν := μ)
    have hc : Continuous (fun p : (X × ℝ) × G => f p.1.1 p.2) :=
      hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    apply Continuous.stronglyMeasurable
    unfold uncurry
    fun_prop
  have hi' : Integrable (fun p => ‖kpHeightFourier μ H f p‖ ^ 2) (ρ.prod volume) := by
    refine (integrable_prod_iff (hm.norm.pow 2).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hpl x).1, ?_⟩
    change Integrable (fun x => ∫ s, ‖‖kpHeightFourier μ H f (x, s)‖ ^ 2‖) ρ
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    simp_rw [fun x => (hpl x).2]
    exact hi.integral_prod_left
  refine ⟨hi', ?_⟩
  rw [integral_prod _ hi', integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun x => (hpl x).2)

end Langlands.KazhdanPatterson
