import Langlands.Analysis.Local.CompactFactorizationModularComparison

/-!
# Right translation of modular functions over a compact factor

Let `ι : P → G` be a closed embedding of second countable locally compact groups and `K` a
compact subgroup of `G` with `G = ι(P) K`, where `G` is unimodular. A function `φ ≥ 0` on `G`
with `φ(ι(q) g) = Δ_P(q) φ(g)`, where `Δ_P` is the modular character of `P`, has the same
integral over `K` and over its right translates `K g`.
-/

noncomputable section

namespace Langlands.CompactFactorization

open MeasureTheory MeasureTheory.Measure Set Topology Filter
open scoped NNReal ENNReal Pointwise

universe u v

set_option linter.unusedSectionVars false

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [LocallyCompactSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]

/-- A slice function for `φ`: a measurable `f ≥ 0` on `G` whose integral along every left
`ι(P)`-orbit `q ↦ f (ι q * g)` is `φ g`. It exists for every measurable `φ` transforming by
the modular character of `P` when `G = ι(P) K` with `K` compact. -/
theorem exists_slice_of_modular (ι : P →* G) (hι : IsClosedEmbedding ι)
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (hPK : ∀ g : G, ∃ q : P, ∃ k ∈ K, ι q * k = g) (μP : Measure P) [IsHaarMeasure μP]
    (φ : G → ℝ≥0∞) (hφ : Measurable φ)
    (hequiv : ∀ (q : P) (g : G), φ (ι q * g) = (Measure.modularCharacter q : ℝ≥0∞) * φ g) :
    ∃ f : G → ℝ≥0∞, Measurable f ∧ ∀ g : G, ∫⁻ q, f (ι q * g) ∂μP = φ g := by
  have hιc : Continuous ι := hι.continuous
  obtain ⟨W, hWc, hW1⟩ := exists_compact_mem_nhds (1 : G)
  set B : Set G := W * (K : Set G) with hBdef
  have hBc : IsCompact B := hWc.mul hK
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  let b : G → ℝ≥0∞ := fun g => ∫⁻ q, B.indicator 1 (ι q * g) ∂μP
  have hjoint : Measurable (fun z : P × G => B.indicator (1 : G → ℝ≥0∞) (ι z.1 * z.2)) :=
    (measurable_one.indicator hBm).comp
      ((hιc.comp continuous_fst).mul continuous_snd).measurable
  have hb_meas : Measurable b := hjoint.lintegral_prod_left'
  have hslice_meas : ∀ g : G, Measurable (fun q : P => B.indicator (1 : G → ℝ≥0∞) (ι q * g)) :=
    fun g => (measurable_one.indicator hBm).comp ((hιc.mul continuous_const).measurable)
  have hb_eq : ∀ g : G, b g = μP ((fun q : P => ι q * g) ⁻¹' B) := by
    intro g
    have hind : (fun q : P => B.indicator (1 : G → ℝ≥0∞) (ι q * g)) =
        ((fun q : P => ι q * g) ⁻¹' B).indicator 1 := by
      funext q
      rfl
    have hS : MeasurableSet ((fun q : P => ι q * g) ⁻¹' B) :=
      hBm.preimage (hιc.mul continuous_const).measurable
    change ∫⁻ q, (fun q : P => B.indicator (1 : G → ℝ≥0∞) (ι q * g)) q ∂μP = _
    rw [hind]
    exact lintegral_indicator_one hS
  have hb_equiv : ∀ (q₀ : P) (g : G),
      b (ι q₀ * g) = (Measure.modularCharacter q₀ : ℝ≥0∞) * b g := by
    intro q₀ g
    have hrw : ∀ q : P, B.indicator (1 : G → ℝ≥0∞) (ι q * (ι q₀ * g)) =
        B.indicator 1 (ι (q * q₀) * g) := fun q => by rw [map_mul, mul_assoc]
    change ∫⁻ q, B.indicator 1 (ι q * (ι q₀ * g)) ∂μP = _
    simp_rw [hrw]
    have hmap := map_right_mul_eq_modularCharacterFun_smul μP q₀
    calc ∫⁻ q, B.indicator 1 (ι (q * q₀) * g) ∂μP
        = ∫⁻ q, B.indicator 1 (ι q * g) ∂(Measure.map (· * q₀) μP) :=
          (lintegral_map (hslice_meas g) (measurable_mul_const q₀)).symm
      _ = _ := by
          rw [hmap, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
          rfl
  have hb_fin : ∀ g : G, b g ≠ ∞ := by
    intro g
    rw [hb_eq]
    have hc : IsCompact ((fun q : P => ι q * g) ⁻¹' B) := by
      have h1 : IsCompact ((fun x : G => x * g) ⁻¹' B) :=
        (Homeomorph.mulRight g).isCompact_preimage.mpr hBc
      exact hι.isCompact_preimage h1
    exact hc.measure_lt_top.ne
  have hb_pos : ∀ g : G, b g ≠ 0 := by
    intro g
    rw [hb_eq]
    obtain ⟨q₀, k₀, hk₀, rfl⟩ := hPK g
    have hsub : (fun q : P => ι (q * q₀)) ⁻¹' W ⊆ (fun q : P => ι q * (ι q₀ * k₀)) ⁻¹' B := by
      intro q hq
      refine ⟨ι (q * q₀), hq, k₀, hk₀, ?_⟩
      simp only [map_mul, mul_assoc]
    have hn : (fun q : P => ι (q * q₀)) ⁻¹' W ∈ 𝓝 q₀⁻¹ := by
      have hcont : Continuous (fun q : P => ι (q * q₀)) :=
        hιc.comp (continuous_id.mul continuous_const)
      apply hcont.continuousAt.preimage_mem_nhds
      simpa using hW1
    exact (measure_pos_of_mem_nhds μP (Filter.mem_of_superset hn hsub)).ne'
  refine ⟨fun g => B.indicator 1 g * φ g * (b g)⁻¹,
    ((measurable_one.indicator hBm).mul hφ).mul hb_meas.inv, fun g => ?_⟩
  have hpt : ∀ q : P, B.indicator 1 (ι q * g) * φ (ι q * g) * (b (ι q * g))⁻¹ =
      B.indicator 1 (ι q * g) * (φ g * (b g)⁻¹) := by
    intro q
    have hΔ0 : (Measure.modularCharacter q : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Measure.modularCharacterFun_pos q).ne'
    have hΔt : (Measure.modularCharacter q : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    rw [hequiv, hb_equiv, ENNReal.mul_inv (Or.inl hΔ0) (Or.inl hΔt)]
    calc B.indicator 1 (ι q * g) * ((Measure.modularCharacter q : ℝ≥0∞) * φ g) *
          ((Measure.modularCharacter q : ℝ≥0∞)⁻¹ * (b g)⁻¹)
        = B.indicator 1 (ι q * g) * (((Measure.modularCharacter q : ℝ≥0∞) *
            (Measure.modularCharacter q : ℝ≥0∞)⁻¹) * (φ g * (b g)⁻¹)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hΔ0 hΔt, one_mul]
  simp_rw [hpt]
  rw [lintegral_mul_const _ (hslice_meas g)]
  change b g * (φ g * (b g)⁻¹) = φ g
  rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (hb_pos g) (hb_fin g), mul_one]

/-- **Right translation over a compact factor.** Let `ι : P → G` be a closed embedding and
`K` a compact subgroup with `G = ι(P) K`, and let `G` carry a right invariant Haar measure.
If `φ ≥ 0` is measurable with `φ(ι(q) g) = Δ_P(q) φ(g)`, then
`∫_K φ(k g) dk = ∫_K φ(k) dk` for every `g ∈ G` and every Haar measure on `K`. No product
decomposition `P × K ≃ G` is assumed; `ι(P) ∩ K` may be nontrivial. -/
theorem lintegral_compact_mul_right_of_modular_hom (ι : P →* G) (hι : IsClosedEmbedding ι)
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (hPK : ∀ g : G, ∃ q : P, ∃ k ∈ K, ι q * k = g)
    (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
    (ν : Measure K) [IsHaarMeasure ν] (φ : G → ℝ≥0∞) (hφ : Measurable φ)
    (hequiv : ∀ (q : P) (g : G), φ (ι q * g) = (Measure.modularCharacter q : ℝ≥0∞) * φ g)
    (g : G) : ∫⁻ k, φ ((k : G) * g) ∂ν = ∫⁻ k, φ (k : G) ∂ν := by
  have : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))
  have : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μP : Measure P := Measure.haar
  have hιc : Continuous ι := hι.continuous
  obtain ⟨c, hc, hμ⟩ := exists_pos_eq_smul_map_hom_mul_prod μ ι hι K hK hPK μP ν
  have hm : Measurable (fun p : P × K => ι p.1 * (p.2 : G)) :=
    ((hιc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hint : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂μ = c * ∫⁻ k, ∫⁻ q, f (ι q * (k : G)) ∂μP ∂ν := by
    intro f hf
    rw [hμ, lintegral_smul_measure, lintegral_map hf hm,
      lintegral_prod_symm (fun a : P × K => f (ι a.1 * (a.2 : G))) (hf.comp hm).aemeasurable,
      ENNReal.smul_def, smul_eq_mul]
  obtain ⟨f, hf, hslice⟩ := exists_slice_of_modular ι hι K hK hPK μP φ hφ hequiv
  have hfg : Measurable (fun y => f (y * g)) := hf.comp (measurable_mul_const g)
  have htranslate : ∫⁻ y, f (y * g) ∂μ = ∫⁻ y, f y ∂μ := by
    rw [← lintegral_map hf (measurable_mul_const g), map_mul_right_eq_self]
  have e₁ := hint _ hfg
  have e₂ := hint f hf
  simp only [mul_assoc, hslice] at e₁ e₂
  have hkey : (c : ℝ≥0∞) * ∫⁻ k, φ ((k : G) * g) ∂ν = (c : ℝ≥0∞) * ∫⁻ k, φ (k : G) ∂ν :=
    e₁.symm.trans (htranslate.trans e₂)
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  exact (ENNReal.mul_right_inj hc0 ENNReal.coe_ne_top).mp hkey

end Langlands.CompactFactorization
