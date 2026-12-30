import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Height ball volumes from summable weights on a compact cover -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.HeightBall

open Filter MeasureTheory _root_.Topology

universe u v

/-- A height cutoff leaves only polynomially many indices when an inverse power
of the height shifted by one is summable. -/
theorem indices {I : Type v} (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (d : ℕ)
    (hs : Summable fun i => (1 + b i) ^ (-(d : ℝ))) :
    ∃ P : ℝ, 0 < P ∧ ∀ R : ℝ, 0 < R →
      ∃ s : Finset I, (∀ i, 1 + b i ≤ R → i ∈ s) ∧ (s.card : ℝ) ≤ P * R ^ d := by
  classical
  let w (i : I) := ((1 + b i) ^ d)⁻¹
  have hw : Summable w := by
    convert! hs using 1
    funext i
    rw [Real.rpow_neg (by linarith [hb i] : 0 ≤ 1 + b i), Real.rpow_natCast]
  have hp (i : I) : 0 ≤ w i := by
    have := hb i
    unfold w
    positivity
  refine ⟨max 1 (∑' i, w i), lt_max_of_lt_left zero_lt_one, fun R hR => ?_⟩
  have hrd := pow_pos hR d
  have hf : {i | ¬w i < (R ^ d)⁻¹}.Finite :=
    eventually_cofinite.mp (hw.tendsto_cofinite_zero.eventually (gt_mem_nhds (inv_pos.mpr hrd)))
  let s := hf.toFinset
  have hm (i : I) : i ∈ s ↔ (R ^ d)⁻¹ ≤ w i := by
    simp [s]
  refine ⟨s, fun i hi => (hm i).2 ?_, ?_⟩
  · exact inv_anti₀ (pow_pos (by linarith [hb i] : 0 < 1 + b i) d)
      (pow_le_pow_left₀ (by linarith [hb i]) hi d)
  rw [← div_le_iff₀ hrd, div_eq_mul_inv]
  calc
    _ = ∑ _i ∈ s, (R ^ d)⁻¹ := by simp
    _ ≤ ∑ i ∈ s, w i := Finset.sum_le_sum fun i hi => (hm i).1 hi
    _ ≤ ∑' i, w i := hw.sum_le_tsum s (fun i _ => hp i)
    _ ≤ _ := le_max_right _ _

/-- Left translates of one compact set suffice. The centers need only form
an indexed family with summable inverse weights. -/
theorem volume {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (dt : Measure H) [dt.IsHaarMeasure]
    (b : H → ℝ) (hb : Continuous b) (hb₀ : ∀ h, 0 ≤ b h)
    (hmul : ∀ x y, b (x * y) ≤ b x + b y) (hinv : ∀ x, b x⁻¹ = b x)
    {I : Type v} (p : I → H) {C : Set H} (hC : IsCompact C)
    (hcover : ∀ t, ∃ i, ∃ z ∈ C, t = p i * z)
    (d : ℕ) (hs : Summable fun i => (1 + b (p i)) ^ (-(d : ℝ))) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℝ, 0 ≤ N →
      dt.real {t | b t ≤ N} ≤ A * (N + 1) ^ d := by
  classical
  obtain ⟨M, hM⟩ := hC.bddAbove_image hb.continuousOn
  let L := max 0 M + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨P, hP, hcount⟩ := indices (fun i => b (p i)) (fun i => hb₀ _) d hs
  refine ⟨max 1 (P * L ^ d * dt.real C), lt_max_of_lt_left zero_lt_one, fun N hN => ?_⟩
  obtain ⟨s, hmem, hcard⟩ := hcount (L * (N + 1)) (by positivity)
  let D (i : I) := (fun t => (p i)⁻¹ * t) ⁻¹' C
  have hD (i : I) : dt (D i) = dt C := measure_preimage_mul dt _ C
  have hsub : {t | b t ≤ N} ⊆ ⋃ i ∈ s, D i := by
    intro t ht
    change b t ≤ N at ht
    obtain ⟨i, z, hz, he⟩ := hcover t
    have hi : b (p i) ≤ N + max 0 M := by
      have h := hmul t z⁻¹
      rw [hinv, show t * z⁻¹ = p i by rw [he, mul_inv_cancel_right]] at h
      exact h.trans (add_le_add ht ((hM (Set.mem_image_of_mem b hz)).trans (le_max_right _ _)))
    refine Set.mem_iUnion₂.mpr ⟨i, hmem i ?_, ?_⟩
    · unfold L
      linarith [mul_nonneg (le_max_left 0 M) hN]
    · change (p i)⁻¹ * t ∈ C
      rwa [he, inv_mul_cancel_left]
  have hfin : dt (⋃ i ∈ s, D i) ≠ ⊤ :=
    ne_of_lt ((measure_biUnion_finset_le s D).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ => by rw [hD]; exact hC.measure_lt_top))
  calc
    _ ≤ dt.real (⋃ i ∈ s, D i) := measureReal_mono hsub hfin
    _ ≤ ∑ i ∈ s, dt.real (D i) := measureReal_biUnion_finset_le s D
    _ = (s.card : ℝ) * dt.real C := by simp [measureReal_def, hD]
    _ ≤ P * (L * (N + 1)) ^ d * dt.real C := mul_le_mul_of_nonneg_right hcard measureReal_nonneg
    _ = P * L ^ d * dt.real C * (N + 1) ^ d := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Langlands.Endoscopy.LieKernel.HeightBall
