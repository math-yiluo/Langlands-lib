import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Global.LeftCosetWeilMeasure

/-! # Compact cutoffs for central periodization -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.QuotientIntegration Langlands.Global Set
open scoped NNReal ENNReal Pointwise Classical

variable {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z] (Λ : Subgroup Z) [DiscreteTopology Λ]

/-- A continuous weight of compact support whose left translates sum to one. -/
def kpTraceCutoff (Λ : Subgroup Z) (w : Z → ℂ) : Prop :=
  Continuous w ∧ HasCompactSupport w ∧ ∀ z, ∑' a : Λ, w (a.val * z) = 1

theorem exists_kpTraceCutoff [LocallyCompactSpace Z] [SecondCountableTopology Z]
    {B : Set Z} (hB : IsCompact B) (hr : ∀ z : Z, ∃ a : Λ, a.val * z ∈ B) :
    ∃ w : Z → ℂ, kpTraceCutoff Λ w := by
  have hd : IsDiscrete (Λ : Set Z) := SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  let := LeftCosetSpace.isFiniteMeasureOnCompacts_count Λ hd
  let : (Measure.count : Measure Λ).IsOpenPosMeasure := ⟨fun _ _ h => Measure.count_ne_zero h⟩
  obtain ⟨ρ, hc, hρ, hs⟩ := exists_continuous_isNormalizingFunction Λ
    Subgroup.isClosed_of_discreteTopology (Measure.count : Measure Λ)
  obtain ⟨T, ht, hT⟩ := hs B hB
  refine ⟨fun z => ((ρ z : ℝ) : ℂ), by fun_prop, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact ht
    intro z hz
    obtain ⟨a, ha⟩ := hr z
    have he : (a⁻¹).val * (a.val * z) = z := inv_mul_cancel_left _ _
    rw [← he]
    apply hT a⁻¹ _ ha
    rw [he]
    intro h
    apply hz
    simp [h]
  · intro z
    have he := ((isNormalizingFunction_count_iff Λ _).mp hρ).2 z
    have ht' := congrArg ENNReal.toReal he
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top), ENNReal.toReal_one] at ht'
    change ∑' a : Λ, (ρ (a.val * z) : ℝ) = 1 at ht'
    rw [← Complex.ofReal_tsum (fun a : Λ => (ρ (a.val * z) : ℝ)), ht', Complex.ofReal_one]

/-- The weighted translate integral before periodization. -/
def kpTraceCutoffIntegral (μ : Measure Z) (w F : Z → ℂ) (a : Z) : ℂ :=
  ∫ z, w z * F (a * z) ∂μ

theorem kpTraceCutoff.sum_integral {w : Z → ℂ} (hw : kpTraceCutoff Λ w)
    (μ : Measure Z) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {F : Z → ℂ} (hc : Continuous F) (hf : HasCompactSupport F) :
    (Function.support (fun a : Λ => kpTraceCutoffIntegral μ w F a.val)).Finite ∧
    ∑' a : Λ, kpTraceCutoffIntegral μ w F a.val = ∫ z, F z ∂μ := by
  let f : Λ → Z → ℂ := fun a z => w (a.val⁻¹ * z) * F z
  have he (a : Λ) : kpTraceCutoffIntegral μ w F a.val = ∫ z, f a z ∂μ := by
    rw [← integral_mul_left_eq_self (f a) a.val]
    simp only [f, inv_mul_cancel_left, kpTraceCutoffIntegral]
  have hi (a : Λ) : Integrable (f a) μ :=
    ((hw.1.comp (continuous_const.mul continuous_id)).mul hc).integrable_of_hasCompactSupport
      (hf.mul_left (f := fun z => w (a.val⁻¹ * z)))
  have hΛ : IsClosed (Λ : Set Z) := Subgroup.isClosed_of_discreteTopology
  have ht := (hΛ.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hf.isCompact.mul hw.2.1.isCompact.inv)).finite_of_discrete
  have hs (a : Λ) (ha : a ∉ ht.toFinset) (z : Z) : f a z = 0 := by
    by_contra hn
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hn
    apply ha
    rw [Set.Finite.mem_toFinset]
    exact ⟨z, subset_closure h₂, (a.val⁻¹ * z)⁻¹, inv_mem_inv.mpr (subset_closure h₁),
      by simp⟩
  have hv (a : Λ) (ha : a ∉ ht.toFinset) : kpTraceCutoffIntegral μ w F a.val = 0 := by
    rw [he, show f a = 0 from funext (hs a ha)]
    simp
  refine ⟨ht.toFinset.finite_toSet.subset (fun a ha => by_contra fun hn => ha (hv a hn)), ?_⟩
  rw [tsum_eq_sum hv]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun a _ => hi a)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change ∑ a ∈ ht.toFinset, f a z = F z
    have heq : ∑' a, f a z = ∑ a ∈ ht.toFinset, f a z := tsum_eq_sum fun a ha => hs a ha z
    refine heq.symm.trans ?_
    change ∑' a : Λ, w (a.val⁻¹ * z) * F z = F z
    have hinv : ∑' a : Λ, w (a.val⁻¹ * z) = 1 :=
      ((Equiv.inv Λ).tsum_eq (fun a : Λ => w (a.val * z))).trans (hw.2.2 z)
    rw [tsum_mul_right, hinv, one_mul]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (j : Z →* G) (ω : Z →* ℂˣ) (μ : Measure Z)

/-- Central averaging with a compactly supported weight. -/
def kpTraceCutoffAverage (w : Z → ℂ) (f : G → ℂ) (g : G) : ℂ :=
  ∫ z, w z * (f (j z * g) * (ω z : ℂ)) ∂μ

omit [IsTopologicalGroup Z] [T2Space Z] [DiscreteTopology Λ] [T2Space G] in
theorem kpTraceCutoffAverage_compact [IsFiniteMeasureOnCompacts μ]
    (hj : Continuous j) (hω : Continuous ω) {w : Z → ℂ} (hw : kpTraceCutoff Λ w)
    {f : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f) :
    Continuous (kpTraceCutoffAverage j ω μ w f) ∧ HasCompactSupport (kpTraceCutoffAverage j ω μ w f) := by
  constructor
  · apply continuousOn_univ.mp
    unfold kpTraceCutoffAverage
    apply continuousOn_integral_of_compact_support hw.2.1.isCompact
    · apply Continuous.continuousOn
      exact (hw.1.comp continuous_snd).mul
        ((hc.comp ((hj.comp continuous_snd).mul continuous_fst)).mul
          (Units.continuous_val.comp (hω.comp continuous_snd)))
    · intro g z _ hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · apply HasCompactSupport.of_support_subset_isCompact ((hw.2.1.isCompact.image hj).inv.mul hf.isCompact)
    intro g hg
    obtain ⟨z, hz⟩ := exists_ne_zero_of_integral_ne_zero (show
      (∫ z, w z * (f (j z * g) * (ω z : ℂ)) ∂μ) ≠ 0 from hg)
    obtain ⟨hw', hf', _⟩ := (and_congr_right (fun _ => mul_ne_zero_iff)).mp (mul_ne_zero_iff.mp hz)
    exact ⟨(j z)⁻¹, inv_mem_inv.mpr ⟨z, subset_closure hw', rfl⟩, j z * g, subset_closure hf',
      inv_mul_cancel_left _ _⟩

omit [T2Space G] in
theorem kpTraceCutoffAverage_sum [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hj : Topology.IsClosedEmbedding j) (hz : ∀ a : Λ, j a.val ∈ Subgroup.center G)
    (hω : Continuous ω) (ht : ∀ a : Λ, ω a.val = 1) {w : Z → ℂ} (hw : kpTraceCutoff Λ w)
    {f : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f) (g : G) :
    (Function.support (fun a : Λ => kpTraceCutoffAverage j ω μ w f (j a.val * g))).Finite ∧
      ∑' a : Λ, kpTraceCutoffAverage j ω μ w f (j a.val * g) =
        ∫ z, f (j z * g) * (ω z : ℂ) ∂μ := by
  let F : Z → ℂ := fun z => f (j z * g) * (ω z : ℂ)
  have hfc : Continuous F :=
    (hc.comp (hj.continuous.mul continuous_const)).mul (Units.continuous_val.comp hω)
  have hfs : HasCompactSupport F := by
    have he : Topology.IsClosedEmbedding (fun z => j z * g) :=
      (Homeomorph.mulRight g).isClosedEmbedding.comp hj
    apply HasCompactSupport.of_support_subset_isCompact (he.isCompact_preimage hf.isCompact)
    intro z h
    exact subset_closure (mul_ne_zero_iff.mp h).1
  have he : (fun a : Λ => kpTraceCutoffAverage j ω μ w f (j a.val * g)) =
      (fun a : Λ => kpTraceCutoffIntegral μ w F a.val) := by
    funext a
    unfold kpTraceCutoffAverage kpTraceCutoffIntegral
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only [F]
      rw [map_mul, map_mul, ht, one_mul, ← mul_assoc (j z), Subgroup.mem_center_iff.mp (hz a)]
  rw [he]
  exact kpTraceCutoff.sum_integral Λ hw μ hfc hfs

end Langlands.KazhdanPatterson
