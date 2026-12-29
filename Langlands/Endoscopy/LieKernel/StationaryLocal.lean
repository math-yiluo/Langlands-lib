import Langlands.Endoscopy.LieKernel.StationaryPatches

/-! # Integration at one nondegenerate critical point -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {F W V X : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  [NormedAddCommGroup W] [NormedSpace F W] [FiniteDimensional F W] [ProperSpace W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup V] [NormedSpace F V] [IsUltrametricDist V]
  [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X]

/-- Evaluate a neighborhood of one critical point inside a prescribed open region.
The frequency and the cutoff radius are related by `‖a‖ * r ^ 2 = C`. -/
theorem one_patch {ν : Measure X} {μ : Measure W}
    {U : Set W} (hU : U ∈ 𝓝 0) (hmU : MeasurableSet U)
    {c : W → X} (hc : IsOpenEmbedding (fun w : U => c w)) {b : ℝ} (hb : 0 ≤ b)
    (hm : ((ENNReal.ofReal b • μ).restrict U).map c = ν.restrict (c '' U))
    (δ : X → V) (ℓ : X → F) (ψ : AddChar F ℂ) (hop : ∀ᶠ t in 𝓝 (0 : F), ψ t = 1)
    {D : W →L[F] V} (hD : Function.Injective D) (hg : HasFDerivAt (δ ∘ c) D 0)
    (h₀ : δ (c 0) = 0) (Q : W → F) {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ᶠ w in 𝓝 (0 : W), ‖ℓ (c w) - ℓ (c 0) - Q w‖ ≤ M * ‖w‖ ^ 3)
    (I : F → ℂ) {R : ℝ}
    (hI : ∀ a : F, a ≠ 0 → ∀ r : ℝ, 0 < r → R ≤ ‖a‖ * r ^ 2 →
      ∀ L : AddSubgroup W, IsCompact (L : Set W) → IsOpen (L : Set W) →
        (∀ w : W, ‖w‖ ≤ r → w ∈ L) → (∫ w in (L : Set W), ψ (a * Q w) ∂μ) = I a)
    {O : Set X} (hO : O ∈ 𝓝 (c 0)) :
    ∃ s : Set X, IsOpen s ∧ c 0 ∈ s ∧ s ⊆ O ∧
      ∀ᶠ C : ℝ in atTop, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a : F, ‖a‖ * r ^ 2 = C →
        ∀ f : X → ℂ, Integrable f ν → (∀ p ∈ s, ‖δ p‖ ≤ r → f p = ψ (a * ℓ p)) →
        (∫ p in s ∩ {p | ‖δ p‖ ≤ r}, f p ∂ν) = b • (I a * ψ (a * ℓ (c 0))) := by
  have hcc : ContinuousOn c U := continuousOn_iff_continuous_domRestrict.mpr hc.continuous
  have hci : InjOn c U := fun w hw v hv h =>
    congrArg Subtype.val (hc.injective (a₁ := ⟨w, hw⟩) (a₂ := ⟨v, hv⟩) h)
  obtain ⟨K, hK, hk⟩ := injective_bound hD
  have hsmall : ∀ᶠ w in 𝓝 (0 : W), w ∈ U ∧ c w ∈ O ∧ ‖δ (c w)‖ = ‖D w‖ ∧
      ‖ℓ (c w) - ℓ (c 0) - Q w‖ ≤ M * ‖w‖ ^ 3 :=
    (eventually_mem_set.mpr hU).and (((hcc.continuousAt hU).eventually hO).and
      ((gradient_norm hg h₀ hK hk).and he))
  obtain ⟨t, ht, hto, ht₀⟩ := mem_nhds_iff.mp hsmall
  have htU : t ⊆ U := fun _ hw => (ht hw).1
  have hs : IsOpen (c '' t) := by
    have e : c '' t = (fun w : U => c w) '' (Subtype.val ⁻¹' t) := by
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, htU hw⟩, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, rfl⟩
    rw [e]
    exact hc.isOpenMap _ (hto.preimage continuous_subtype_val)
  refine ⟨c '' t, hs, mem_image_of_mem _ ht₀, image_subset_iff.mpr (fun w hw => (ht hw).2.1), ?_⟩
  let J := max 1 ‖D‖
  have hJ : 0 < J := lt_max_of_lt_left zero_lt_one
  filter_upwards [eventually_ge_atTop (R * J ^ 2), eventually_gt_atTop (0 : ℝ)] with C hC hC₀
  filter_upwards [self_mem_nhdsWithin,
    (band_small hK hk (hto.mem_nhds ht₀)).filter_mono nhdsWithin_le_nhds,
    cubic_trivial hK hk ψ hop hM C] with r hr ht' hcubic a ha f hf hfp
  change 0 < r at hr
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp only [norm_zero, zero_mul] at ha
    exact hC₀.ne ha
  have hbt := ht' hr
  have hbg : c '' t ∩ {p | ‖δ p‖ ≤ r} = c '' (band D hr : Set W) := by
    ext p
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hg'⟩
      exact ⟨w, show ‖D w‖ ≤ r from (ht hw).2.2.1 ▸ (show ‖δ (c w)‖ ≤ r from hg'), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_image_of_mem _ (hbt hw), (ht (hbt hw)).2.2.1.le.trans hw⟩
  have hkc := band_compact hr hK hk
  have hko := band_open D hr
  have hi := hI a ha₀ (r / J) (div_pos hr hJ) (by
    rw [div_pow, ← mul_div_assoc, ha, le_div_iff₀ (by positivity)]
    exact hC) (band D hr) hkc hko (band_contains D hr)
  rw [hbg, chart_integral hmU hcc hci hb hm (hbt.trans htU) hkc hf, ← hi, ← integral_mul_const]
  congr 1
  apply setIntegral_congr_fun hko.measurableSet
  intro w hw
  have htw := hbt hw
  have herror := hcubic a ha w hw _ (ht htw).2.2.2
  have heq : a * ℓ (c w) = a * (ℓ (c w) - ℓ (c 0) - Q w) + (a * Q w + a * ℓ (c 0)) := by ring
  dsimp only
  rw [hfp (c w) (mem_image_of_mem _ htw) ((ht htw).2.2.1.le.trans hw), heq,
    ψ.map_add_eq_mul, herror, one_mul, ψ.map_add_eq_mul]

end Langlands.Endoscopy.LieKernel.Stationary
