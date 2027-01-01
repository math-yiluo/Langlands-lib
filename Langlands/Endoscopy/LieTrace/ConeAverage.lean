import Langlands.Endoscopy.LieTrace.ConeSeries
import Langlands.HarmonicAnalysis.Bicharacter.Fourier

/-! # Comparing pullbacks by averaging over small cosets -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.Cone
open Filter Set Metric MeasureTheory HarmonicAnalysis Hecke.TestFunction
open scoped _root_.Topology NNReal

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure] (D : Distribution X)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma coset_eval (L : AddSubgroup X) (ho : IsOpen (L : Set X))
    (hc : IsCompact (L : Set X)) (x y : X) [Decidable (y - x ∈ L)] :
    latticeCosetTest L ho hc x y = if y - x ∈ L then 1 else 0 := by
  classical
  have h : QuotientAddGroup.mk' L y = QuotientAddGroup.mk' L x ↔ y - x ∈ L := by
    rw [← sub_eq_zero, ← map_sub]
    exact QuotientAddGroup.eq_zero_iff _
  simp only [latticeCosetTest_apply, h]

private lemma average (L : AddSubgroup X) (ho : IsOpen (L : Set X))
    (hc : IsCompact (L : Set X)) (f : SchwartzBruhat X) (hf : f ∈ latticeInvariantTests L) :
    Integrable (fun x => f x * D (latticeCosetTest L ho hc x)) μ ∧
    (∫ x, f x * D (latticeCosetTest L ho hc x) ∂μ) = (μ.real (L : Set X) : ℂ) * D f := by
  classical
  rw [← show Submodule.span ℂ _ = latticeInvariantTests L from latticeCosetSpan L ho hc] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    let χ := latticeCosetTest L ho hc
    have eq : (fun y => χ x y * D (χ y)) = (fun y => χ x y * D (χ x)) := by
      funext y
      by_cases h : QuotientAddGroup.mk' L y = QuotientAddGroup.mk' L x
      · have he : χ y = χ x := by
          ext z
          simp only [χ, latticeCosetTest_apply, h]
        rw [he]
      · simp only [χ, latticeCosetTest_apply, ite_eq_right h, zero_mul]
    rw [eq, integral_mul_const]
    refine ⟨((χ x).continuous.integrable_of_hasCompactSupport (χ x).hasCompactSupport).mul_const _, ?_⟩
    congr 1
    rw [← integral_add_left_eq_self (fun y => χ x y) x]
    have he : (fun y => χ x (x + y)) = (L : Set X).indicator (fun _ => (1 : ℂ)) := by
      funext y
      simp [χ, coset_eval, Set.indicator]
    rw [he, integral_indicator_const _ ho.measurableSet, Complex.real_smul, mul_one]
  | zero => simp
  | add f g _ _ ih ik =>
    simp only [Submodule.coe_add, Pi.add_apply, add_mul, map_add, mul_add]
    exact ⟨ih.1.add ik.1, by rw [integral_add ih.1 ik.1, ih.2, ik.2]⟩
  | smul c f _ ih =>
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, mul_assoc]
    exact ⟨ih.1.const_mul c, by rw [integral_const_mul, ih.2, mul_left_comm]⟩

private lemma average_map (L : AddSubgroup X) (ho : IsOpen (L : Set X))
    (hc : IsCompact (L : Set X)) (f : SchwartzBruhat X) (A : X ≃ₜ X) (a : ℝ≥0)
    (ha : μ.map A.symm = a • μ) (hf : pullback A.symm f ∈ latticeInvariantTests L) :
    (μ.real (L : Set X) : ℂ) * D (pullback A.symm f) =
      (a : ℝ) * ∫ x, f x * D (latticeCosetTest L ho hc (A x)) ∂μ := by
  have he := A.symm.measurableEmbedding.integral_map (μ := μ)
    (fun x => f x * D (latticeCosetTest L ho hc (A x)))
  rw [ha, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at he
  rw [← (average μ D L ho hc _ hf).2, he]
  simp only [pullback_apply, Homeomorph.apply_symm_apply]

variable [IsUltrametricDist X] [ProperSpace X]

/-- The local action may vary point by point, provided each such action
is an isometry preserving the distribution. -/
lemma compare (A e : X ≃ₜ X) (a b : ℝ≥0) (ha : μ.map A.symm = a • μ)
    (hb : μ.map e.symm = b • μ) (f : SchwartzBruhat X)
    (he : ∀ x ∈ Function.support f, ∃ y : X,
      ∃ k l : X → X, Isometry k ∧ Isometry l ∧ ScalesOn D univ k 1 ∧ ScalesOn D univ l 1 ∧
        A x = k y ∧ e x = l y) :
    ((b : ℝ) : ℂ) * D (pullback A.symm f) = ((a : ℝ) : ℂ) * D (pullback e.symm f) := by
  classical
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    ((eventually_add_eq_of_mem_schwartzBruhatSubmodule (pullback A.symm f).property).and
      (eventually_add_eq_of_mem_schwartzBruhatSubmodule (pullback e.symm f).property))
  let L : AddSubgroup X := {
    carrier := closedBall 0 r
    zero_mem' := mem_closedBall_self hr.le
    add_mem' := by
      intro x y hx hy
      simp only [mem_closedBall, dist_zero_right] at *
      exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    neg_mem' := by intro x hx; simpa using hx }
  have ho : IsOpen (L : Set X) := IsUltrametricDist.isOpen_closedBall _ hr.ne'
  have hc : IsCompact (L : Set X) := isCompact_closedBall _ _
  have hi (y : X) (k : X → X) (hk : Isometry k) (hs : ScalesOn D univ k 1) :
      D (latticeCosetTest L ho hc (k y)) = D (latticeCosetTest L ho hc y) := by
    symm
    rw [← one_mul (D (latticeCosetTest L ho hc (k y)))]
    apply hs _ _ (subset_univ _) (subset_univ _)
    intro z
    have H : k z - k y ∈ L ↔ z - y ∈ L := by
      change k z - k y ∈ closedBall (0 : X) r ↔ z - y ∈ closedBall (0 : X) r
      simp only [mem_closedBall, dist_zero_right, ← dist_eq_norm, hk.dist_eq]
    simp only [coset_eval, H]
  have hi' : (fun x => f x * D (latticeCosetTest L ho hc (A x))) =
      (fun x => f x * D (latticeCosetTest L ho hc (e x))) := by
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    obtain ⟨y, k, l, hk, hl, hs, ht, hx, hy⟩ := he x hx
    rw [hx, hy, hi y k hk hs, hi y l hl ht]
  have hp : 0 < μ.real (L : Set X) :=
    ENNReal.toReal_pos (ho.measure_pos μ ⟨_, L.zero_mem⟩).ne' hc.measure_lt_top.ne
  apply mul_left_cancel₀ (show (μ.real (L : Set X) : ℂ) ≠ 0 by exact_mod_cast hp.ne')
  rw [mul_left_comm, average_map μ D L ho hc f A a ha (fun _ ht => (h ht).1),
    hi', mul_left_comm, ← average_map μ D L ho hc f e b hb (fun _ ht => (h ht).2), mul_left_comm]

end Langlands.Endoscopy.LieTrace.Cone
