import Langlands.Analysis.OpenProductTestStatement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.QuotientIntegration
open MeasureTheory MeasureTheory.Measure Topology Filter Set
open scoped NNReal

/-- Transfer a test through the open embedding and absorb the Haar ratio into it. -/
theorem openProductTest : OpenProductTestStatement := by
  intro E H L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj μ _ ν _
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  let ρ := haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts L)
  have hρ : ρ univ = 1 := haarMeasure_self
  have hm := IsHaarMeasure.comap (mH := inferInstance) μ hj
  let c := haarScalarFactor (ν.prod ρ) (μ.comap j)
  have hratio : ν.prod ρ = c • μ.comap j := isMulLeftInvariant_eq_smul _ _
  refine ⟨c, haarScalarFactor_pos_of_isHaarMeasure _ _, ?_⟩
  intro f hf hfc
  let g (a : H × L) := (c : ℝ) • f a.1
  let k := Function.extend j g (fun _ => 0)
  have he (a : H × L) : k (j a) = (c : ℝ) • f a.1 := hj.injective.extend_apply g _ a
  have hz (x : E) (hx : x ∉ j.range) : k x = 0 := Function.extend_apply' g _ x hx
  have ho : IsOpen (j.range : Set E) := hj.isOpen_range
  have hc := j.range.isClosed_of_isOpen ho
  refine ⟨k, ?_, ?_, he, hz, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ j.range
    · obtain ⟨a, rfl⟩ := hx
      rw [ContinuousAt, ← hj.map_nhds_eq, tendsto_map'_iff, he]
      have hg : Continuous g := (hf.comp continuous_fst).const_smul (c : ℝ)
      rw [show k ∘ j = g from funext he]
      exact hg.continuousAt
    · have hzero : k =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy using hz y hy
      exact continuousAt_const.congr hzero.symm
  · apply HasCompactSupport.of_support_subset_isCompact
      ((hfc.prod (isCompact_univ (X := L))).image hj.continuous)
    intro x hx
    obtain ⟨a, rfl⟩ : x ∈ j.range := Classical.byContradiction fun h => hx (hz x h)
    refine ⟨a, ⟨subset_tsupport f ?_, mem_univ _⟩, rfl⟩
    intro ha
    exact hx (by rw [he, ha, smul_zero])
  · intro x l
    by_cases hx : x ∈ j.range
    · obtain ⟨a, rfl⟩ := hx
      simp only [← map_mul, he, Prod.fst_mul, mul_one, one_mul, and_self]
    · have hl : j (1, l) ∈ j.range := ⟨_, rfl⟩
      rw [hz _ hx, hz _ (by rwa [j.range.mul_mem_cancel_right hl]),
        hz _ (by rwa [j.range.mul_mem_cancel_left hl])]
      exact ⟨rfl, rfl⟩
  · intro W _ _ _ u hu
    have hzero (x : E) (hx : x ∉ Set.range j) : k x • u x = 0 := by rw [hz _ hx, zero_smul]
    have hjm := hj.measurableEmbedding
    let v (a : H) := f a • u (j (a, 1))
    calc
      _ = ∫ x in Set.range j, k x • u x ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ = ∫ a, k (j a) • u (j a) ∂μ.comap j := by
        rw [← hjm.map_comap μ, hjm.integral_map]
      _ = ∫ a, (c : ℝ) • v a.1 ∂μ.comap j := by
        apply integral_congr_ae
        filter_upwards with a
        rw [he, smul_assoc, hu a.1 a.2]
      _ = ∫ a, v a.1 ∂ν.prod ρ := by rw [hratio, integral_smul_nnreal_measure, integral_smul]; rfl
      _ = _ := by rw [integral_fun_fst v, measureReal_def, hρ, ENNReal.toReal_one, one_smul]

end Langlands.QuotientIntegration
