import Langlands.Covering.KazhdanPatterson.KPHeightDensity

noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped Classical ComplexConjugate Topology

namespace Langlands.KazhdanPatterson

variable {G X : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] (A : X → G → G)

/-- Integral of a function over the given family of translates. -/
def kpOrbitIntegral (f : G → ℂ) (g : G) : ℂ := ∫ x, f (A x g) ∂ν

variable (hA : Continuous (uncurry A))
  (hp : ∀ {S T : Set G}, IsCompact S → IsCompact T →
    ∃ B : Set X, IsCompact B ∧ ∀ x g, g ∈ S → A x g ∈ T → x ∈ B)

include hA hp in
omit [T2Space G] [SecondCountableTopology G] [T2Space X] [MeasurableSpace G] [BorelSpace G] [SFinite ν] in
theorem continuous_kpOrbitIntegral {f : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f) :
    Continuous (kpOrbitIntegral ν A f) := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨S, hS, hS'⟩ := exists_compact_mem_nhds g
  obtain ⟨B, hB, he⟩ := hp hS hf.isCompact
  have h : ContinuousOn (kpOrbitIntegral ν A f) S := by
    apply continuousOn_integral_of_compact_support (f := fun g x => f (A x g)) hB
      (hc.comp (hA.comp continuous_swap)).continuousOn
    intro a x ha hx
    exact Classical.byContradiction fun hn => hx (he x a ha (subset_tsupport _ hn))
  exact h.continuousAt hS'

variable (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SFinite μ]

include hA hp in
omit [LocallyCompactSpace G] [SFinite ν] [SFinite μ] in
private theorem orbit_integrable {f j w : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f)
    (hd : Continuous j) (hj : HasCompactSupport j) (hw : Continuous w) :
    Integrable (uncurry fun x g => f g * (j (A x g) * w g)) (ν.prod μ) := by
  have ht : Continuous (uncurry fun x g => f g * (j (A x g) * w g)) :=
    (hc.comp continuous_snd).mul ((hd.comp hA).mul (hw.comp continuous_snd))
  obtain ⟨B, hB, he⟩ := hp hf.isCompact hj.isCompact
  apply ht.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hB.prod hf.isCompact)
  rintro ⟨x,g⟩ h
  change f g * (j (A x g) * w g) ≠ 0 at h
  have hg := subset_tsupport f (left_ne_zero_of_mul h)
  exact ⟨he x g hg (subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul h))), hg⟩

variable (r : X → X) (hr : ∀ φ : X → ℂ, (∫ x, φ (r x) ∂ν) = ∫ x, φ x ∂ν)
  (ha : ∀ x (φ : G → ℂ), (∫ g, φ (A x g) ∂μ) = ∫ g, φ g ∂μ)
  (hi : ∀ x g, A (r x) (A x g) = g)

include hA hp hr ha hi in
omit [LocallyCompactSpace G] in
theorem kpOrbitIntegral_exchange {f j w : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f)
    (hd : Continuous j) (hj : HasCompactSupport j) (hw : Continuous w)
    (hw' : ∀ x g, w (A x g) = w g) :
    (∫ g, f g * (kpOrbitIntegral ν A j g * w g) ∂μ) =
      ∫ g, j g * (kpOrbitIntegral ν A f g * w g) ∂μ := by
  simp only [kpOrbitIntegral, ← integral_mul_const, ← integral_const_mul]
  rw [← integral_integral_swap (orbit_integrable ν A hA hp μ hc hf hd hj hw),
    ← integral_integral_swap (orbit_integrable ν A hA hp μ hd hj hc hf hw)]
  conv_rhs => rw [← hr]
  apply integral_congr_ae
  filter_upwards with x
  conv_rhs => rw [← ha x]
  simp only [hi, hw', mul_left_comm]

private theorem detect_density {f j : ℝ → ℂ} (hc : Continuous f) (hf : HasCompactSupport f)
    (hd : Continuous j) (hj : HasCompactSupport j)
    (h : ∀ ψ : ℝ → ℂ, Continuous ψ → (∫ t, f t * ψ t) = ∫ t, j t * ψ t) : f = j := by
  let d := fun t => f t - j t
  have ht : Continuous d := hc.sub hd
  have hk : HasCompactSupport d := hf.sub hj
  have he : (∫ t, ((‖d t‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    simp only [Complex.ofReal_pow, ← Complex.conj_mul', mul_comm (conj _) (d _)]
    have he := h (fun t => conj (d t)) ht.star
    simp only [d, sub_mul]
    refine (integral_sub ((hc.mul ht.star).integrable_of_hasCompactSupport hf.mul_right)
      ((hd.mul ht.star).integrable_of_hasCompactSupport hj.mul_right)).trans ?_
    exact sub_eq_zero.mpr he
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at he
  funext t
  by_contra hn
  have ht' : Continuous (fun t => ‖d t‖ ^ 2) := ht.norm.pow 2
  have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := volume) (x := t) ht'
    (ht'.integrable_of_hasCompactSupport (hk.comp_left (g := fun z => ‖z‖ ^ 2) (by simp)))
    (fun _ => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))
  exact hpos.ne' he

variable [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] (H : G → ℝ) (a : ℝ → G)
  (hH : Continuous H) (hdiag : Continuous a) (hs : ∀ t g, H (a t * g) = t + H g)

include hH hdiag hs in
omit [T2Space G] [SecondCountableTopology G] [IsFiniteMeasureOnCompacts μ] [SFinite μ] in
theorem kpHeightDensity_regular {f : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f) :
    Continuous (kpHeightDensity μ H a f) ∧ HasCompactSupport (kpHeightDensity μ H a f) := by
  have hd := continuous_kpHeightDensity μ H a hH hdiag (f := fun _ : Unit => f)
    (hc.comp continuous_snd) hf.isCompact (fun _ => subset_tsupport _)
  refine ⟨hd.comp (continuous_const (y := ()) |>.prodMk continuous_id), ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image hH)
  exact fun t ht => Classical.byContradiction fun hn =>
    ht (kpHeightDensity_eq_zero μ H a hs (subset_tsupport _) hn)

include hH hdiag hs hA hp hr ha hi in
omit [IsFiniteMeasureOnCompacts μ] in
/-- Compare the height densities by exchanging the two orbit integrals.
The common factor `c` accounts for a shared complementary test. -/
theorem kpOrbitIntegral_density (hinv : ∀ x g, H (A x g) = H g)
    {f j c : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f)
    (hd : Continuous j) (hj : HasCompactSupport j) (hw : Continuous c)
    {F J : ℝ → ℂ} (hF : Continuous F) (hJ : Continuous J)
    (he : ∀ g, kpOrbitIntegral ν A f g = c g * F (H g))
    (he' : ∀ g, kpOrbitIntegral ν A j g = c g * J (H g)) (t : ℝ) :
    kpHeightDensity μ H a (fun g => f g * c g) t * J t =
      kpHeightDensity μ H a (fun g => j g * c g) t * F t := by
  obtain ⟨hf₁, hf₂⟩ := kpHeightDensity_regular μ H a hH hdiag hs (hc.mul hw) hf.mul_right
  obtain ⟨hj₁, hj₂⟩ := kpHeightDensity_regular μ H a hH hdiag hs (hd.mul hw) hj.mul_right
  refine congrFun (detect_density (hf₁.mul hJ) hf₂.mul_right (hj₁.mul hF) hj₂.mul_right ?_) t
  intro ψ hψ
  have hx := kpOrbitIntegral_exchange ν A hA hp μ r hr ha hi hc hf hd hj (hψ.comp hH)
    (fun x g => congrArg ψ (hinv x g))
  have h₁ := integral_kpHeightDensity_mul μ H a hH hdiag hs (hc.mul hw) hf.mul_right (hJ.mul hψ)
  have h₂ := integral_kpHeightDensity_mul μ H a hH hdiag hs (hd.mul hw) hj.mul_right (hF.mul hψ)
  simp only [he, he', Function.comp_apply, mul_assoc] at hx
  simp only [Pi.mul_apply, mul_assoc] at h₁ h₂ ⊢
  exact h₁.trans (hx.trans h₂.symm)

include hH hdiag hs in
omit [IsFiniteMeasureOnCompacts μ] [T2Space G] in
/-- Covariance under a translation which shifts the height by a constant. -/
theorem kpHeightDensity_shift {f : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f)
    (b : G) (s : ℝ) (hb : ∀ g, H (b * g) = s + H g) :
    kpHeightDensity μ H a (fun g => f (b * g)) = fun t => kpHeightDensity μ H a f (s + t) := by
  have hd := kpHeightDensity_regular μ H a hH hdiag hs hc hf
  have hc' : Continuous (fun g => f (b * g)) := hc.comp (continuous_const.mul continuous_id)
  have hf' : HasCompactSupport (fun g => f (b * g)) := hf.comp_homeomorph (Homeomorph.mulLeft b)
  have he := kpHeightDensity_regular μ H a hH hdiag hs hc' hf'
  refine detect_density he.1 he.2 (hd.1.comp (continuous_const.add continuous_id))
    (hd.2.comp_homeomorph (Homeomorph.addLeft s)) ?_
  intro ψ hψ
  have ht := integral_kpHeightDensity_mul μ H a hH hdiag hs hc hf
    (hψ.comp (continuous_id.sub (continuous_const (y := s))))
  rw [← integral_add_left_eq_self _ s, ← integral_mul_left_eq_self _ b] at ht
  simp only [Function.comp_apply, Pi.sub_apply, id_eq, hb, add_sub_cancel_left] at ht
  rw [integral_kpHeightDensity_mul μ H a hH hdiag hs hc' hf' hψ]
  exact ht.symm

end Langlands.KazhdanPatterson
