import Langlands.Representation.Archimedean.CoverLocalTest
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Normalized compactly supported Schwartz tests on a finite central cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Archimedean MeasureTheory Set Filter Topology
open scoped ContDiff

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

local notation "a" => (fun g : E => ((R.toUnits (p g)) : 𝔸))

/-- Scale a continuous scalar test by the reciprocal of its integral. -/
def normalizeCoverTest [MeasurableSpace E] (μ : Measure E) (b : C(E, ℂ)) : C(E, ℂ) :=
  (∫ g, b g ∂μ)⁻¹ • b

include hp in
/-- A normalized Schwartz bump in an identity neighborhood can be chosen as
the zero extension of an ambient smooth function on an open subset. -/
theorem exists_normalized_coverSchwartz_local_bump [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ] {N : Set E} (hN : N ∈ 𝓝 (1 : E)) :
    ∃ b : C(E, ℂ), HasCompactSupport b ∧ tsupport b ⊆ N ∧
      (b : E → ℂ) ∈ CoverSchwartzSpace R p μ ∧ (∫ g, b g ∂μ) = 1 ∧ (∫ g, ‖b g‖ ∂μ) = 1 ∧
      ∃ (U C : Set E) (f : 𝔸 → ℂ), IsOpen U ∧ IsCompact C ∧ C ⊆ U ∧
        U ∩ a ⁻¹' tsupport f ⊆ C ∧ ContDiff ℝ ∞ f ∧ (b : E → ℂ) = R.coverLocalTest p U f := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : LocallyCompactSpace 𝔸ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let : LocallyCompactSpace G := R.isClosedEmbedding.locallyCompactSpace
  obtain ⟨e, he₁, he⟩ := hp.isLocalHomeomorph 1
  let x : e.source := ⟨1, he₁⟩
  have hsheet : IsOpenEmbedding (e.source.domRestrict (p : E → G)) := by
    rw [he]
    exact e.isOpenEmbedding_restrict
  let : LocallyCompactSpace e.source := hsheet.locallyCompactSpace
  have hv : (Subtype.val : e.source → E) ⁻¹' N ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt hN
  obtain ⟨C₀, hC₀, hC₀N, hC₀c⟩ := local_compact_nhds hv
  let C := (Subtype.val : e.source → E) '' C₀
  have hCc : IsCompact C := hC₀c.image continuous_subtype_val
  have hCN : C ⊆ N := by
    rintro _ ⟨y, hy, rfl⟩
    exact hC₀N hy
  have hCs : C ⊆ e.source := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have ha : IsEmbedding (a ∘ (Subtype.val : e.source → E)) :=
    Units.isOpenEmbedding_val.isEmbedding.comp (R.isEmbedding.comp hsheet.isEmbedding)
  rw [ha.isInducing.nhds_eq_comap x] at hC₀
  obtain ⟨W, hW, hWC⟩ := Filter.mem_comap.mp hC₀
  have hW₁ : W ∈ 𝓝 (1 : 𝔸) := by simpa [x] using hW
  obtain ⟨f, hfW, _, hf, hfr, hf₁⟩ := exists_contDiff_tsupport_subset (n := ⊤) hW₁
  let fc : 𝔸 → ℂ := fun u => (f u : ℂ)
  have hfc : ContDiff ℝ ∞ fc := Complex.ofRealCLM.contDiff.comp hf
  have hfs : Function.support fc = Function.support f := by
    ext u
    simp [fc, Function.mem_support]
  have hs : e.source ∩ a ⁻¹' tsupport fc ⊆ C := by
    intro g hg
    let y : e.source := ⟨g, hg.1⟩
    have hy : (a ∘ (Subtype.val : e.source → E)) y ∈ W := by
      have hgf : a g ∈ tsupport fc := hg.2
      have hgf' : a g ∈ tsupport f := by simpa only [tsupport, hfs] using hgf
      exact hfW hgf'
    exact ⟨y, hWC hy, rfl⟩
  let d : C(E, ℂ) := ⟨R.coverLocalTest p e.source fc,
    R.continuous_coverLocalTest p hp e.open_source hCc.isClosed hCs hs hfc.continuous⟩
  have hdS : tsupport d ⊆ C := R.tsupport_coverLocalTest_subset p hCc.isClosed hs
  have hdc : HasCompactSupport d := hCc.of_isClosed_subset isClosed_closure hdS
  have hd : (d : E → ℂ) ∈ CoverSchwartzSpace R p μ :=
    R.coverLocalTest_mem_schwartz p hp μ e.open_source hCc hCs hs hfc
  have hd₁ : d 1 = 1 := by simp [d, coverLocalTest, he₁, fc, hf₁]
  have hreal (g : E) : d g = (‖d g‖ : ℂ) := by
    by_cases hg : g ∈ e.source
    · have hfg := (hfr (mem_range_self (a g))).1
      simp [d, coverLocalTest, hg, fc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfg]
    · simp [d, coverLocalTest, hg]
  let c := ∫ g, ‖d g‖ ∂μ
  have hci : Integrable (fun g => ‖d g‖) μ :=
    (d.continuous.integrable_of_hasCompactSupport hdc).norm
  have hc : 0 < c := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) hci).2
    have ho : IsOpen (Function.support fun g => ‖d g‖) :=
      d.continuous.norm.isOpen_support
    exact ho.measure_pos μ ⟨1, by simp [Function.mem_support, hd₁]⟩
  have hdint : (∫ g, d g ∂μ) = (c : ℂ) := by
    calc
      (∫ g, d g ∂μ) = ∫ g, (‖d g‖ : ℂ) ∂μ := integral_congr_ae (Eventually.of_forall hreal)
      _ = (c : ℂ) := integral_complex_ofReal
  let b : C(E, ℂ) := (c : ℂ)⁻¹ • d
  have hbS : tsupport b ⊆ tsupport d :=
    tsupport_smul_subset_right (fun _ : E => (c : ℂ)⁻¹) (d : E → ℂ)
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨normalizeCoverTest μ d, ?_⟩
  rw [normalizeCoverTest, hdint]
  change HasCompactSupport b ∧ tsupport b ⊆ N ∧ (b : E → ℂ) ∈ CoverSchwartzSpace R p μ ∧
    (∫ g, b g ∂μ) = 1 ∧ (∫ g, ‖b g‖ ∂μ) = 1 ∧ _
  refine ⟨hdc.of_isClosed_subset isClosed_closure hbS, hbS.trans (hdS.trans hCN),
    (CoverSchwartzSpace R p μ).smul_mem (c : ℂ)⁻¹ hd, ?_, ?_, ?_⟩
  · change (∫ g, (c : ℂ)⁻¹ • d g ∂μ) = 1
    rw [integral_smul, hdint, smul_eq_mul, inv_mul_cancel₀ hc']
  · change (∫ g, ‖(c : ℂ)⁻¹ • d g‖ ∂μ) = 1
    simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      integral_const_mul]
    exact inv_mul_cancel₀ hc.ne'
  · refine ⟨e.source, C, (c : ℂ)⁻¹ • fc, e.open_source, hCc, hCs, ?_,
      hfc.const_smul (c : ℂ)⁻¹, ?_⟩
    · intro g hg
      exact hs ⟨hg.1, tsupport_smul_subset_right (fun _ : 𝔸 => (c : ℂ)⁻¹) fc hg.2⟩
    · funext g
      change (c : ℂ)⁻¹ • R.coverLocalTest p e.source fc g =
        R.coverLocalTest p e.source ((c : ℂ)⁻¹ • fc) g
      by_cases hg : g ∈ e.source <;> simp [coverLocalTest, hg]

include hp in
/-- Every identity neighborhood contains the support of a Schwartz test with
integral and integral of its norm both equal to one. -/
theorem exists_normalized_coverSchwartz_bump [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ] {N : Set E} (hN : N ∈ 𝓝 (1 : E)) :
    ∃ b : C(E, ℂ), HasCompactSupport b ∧ tsupport b ⊆ N ∧
      (b : E → ℂ) ∈ CoverSchwartzSpace R p μ ∧ (∫ g, b g ∂μ) = 1 ∧ (∫ g, ‖b g‖ ∂μ) = 1 := by
  obtain ⟨b, hb, hbN, hbS, hbI, hbL, _⟩ := R.exists_normalized_coverSchwartz_local_bump p hp μ hN
  exact ⟨b, hb, hbN, hbS, hbI, hbL⟩

end Langlands.RealReductive.RealReductiveGroup
