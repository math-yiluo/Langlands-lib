import Langlands.Covering.KazhdanPatterson.KPArchNormalizedWeight

/-! # Smooth compactly supported tests with matching normalized Abel integrals -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix Finset Filter
open scoped ContDiff Matrix.Norms.Operator Topology Classical
variable {k n : ℕ}
local notation:max "Mat" r:max => Matrix (Fin r) (Fin r) ℂ
local notation:max "Uni" r:max => Matrix.unitaryGroup (Fin r) ℂ

def gramMoment (n : ℕ) (T : Mat k) : ℝ := ((rowGram T)^n).trace.re

/-- Inversion-symmetric height measured by power sums of singular squares. -/
def radialHeight (n : ℕ) (T : Mat k) : ℝ := gramMoment n T + gramMoment n T⁻¹

theorem HasSingularSquares.gramMoment_eq (n : ℕ) {T : Mat k} {x : Fin k → ℝ}
    (h : HasSingularSquares T x) : gramMoment n T = ∑ i, (x i)^n := by
  obtain ⟨U,hU⟩ := h
  have hu : U.valᴴ * U.val = 1 := U.property.1
  rw [gramMoment, hU, conj_pow, trace_mul_cycle, hu, one_mul, diagonal_pow]
  simp [trace_diagonal]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]

theorem HasSingularSquares.radialHeight_eq (n : ℕ) {T : Mat k} {x : Fin k → ℝ}
    (hx : ∀ i, 0 < x i) (h : HasSingularSquares T x) :
    radialHeight n T = (∑ i, (x i)^n) + ∑ i, (x i)⁻¹ ^ n := by
  rw [radialHeight, h.gramMoment_eq, (h.inv hx).gramMoment_eq]
  rfl

theorem radialHeight_transfer (n : ℕ) {T S : Mat k} {x : Fin k → ℝ}
    (hx : ∀ i, 0 < x i) (h : HasSingularSquares T x) (h' : HasSingularSquares S (x^n)) :
    radialHeight n T = radialHeight 1 S := by
  rw [h.radialHeight_eq n hx, h'.radialHeight_eq 1 (fun i => pow_pos (hx i) _)]
  simp only [pow_one, inv_pow]

theorem radialHeight_inv (n : ℕ) {T : Mat k} (ht : IsUnit T) :
    radialHeight n T⁻¹ = radialHeight n T := by
  rw [radialHeight, radialHeight, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det T).mp ht),
    add_comm]

theorem radialHeight_mul_unitary (n : ℕ) {T : Mat k} (ht : IsUnit T) (L R : Uni k) :
    radialHeight n (L.val * T * R.val) = radialHeight n T := by
  obtain ⟨x,hx,h⟩ := exists_pos_singularSquares ht
  rw [(h.mul_unitary L R).radialHeight_eq n hx, h.radialHeight_eq n hx]

theorem contDiff_gramMoment (k n : ℕ) : ContDiff ℝ ∞ (gramMoment (k := k) n) := by
  rw [contDiff_iff_contDiffAt]
  intro T
  have ht : ∀ i j : Fin k, ContDiffAt ℝ ∞ (fun Y : Mat k => Y i j) T := fun i j =>
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun Y : Mat k => ∑ i, ((rowGram Y)^n) i i) T :=
    ContDiffAt.sum fun i _ => contDiffAt_matrix_pow (contDiffAt_rowGram ht) n i i
  exact Complex.reCLM.contDiff.contDiffAt.comp T hs

theorem contDiffAt_radialHeight (n : ℕ) {T : Mat k} (ht : IsUnit T) :
    ContDiffAt ℝ ∞ (radialHeight n) T := by
  have hi : ContDiffAt ℝ ∞ (fun Y : Mat k => Y⁻¹) T := by
    obtain ⟨u,rfl⟩ := ht
    simp only [nonsing_inv_eq_ringInverse]
    exact contDiffAt_ringInverse ℝ u
  exact (contDiff_gramMoment k n).contDiffAt.add ((contDiff_gramMoment k n).contDiffAt.comp T hi)

private lemma le_max_of_pow_lt (hn : 0 < n) {x C : ℝ} (h : x^n < C) : x ≤ max C 1 := by
  rcases le_total x 1 with hx|hx
  · exact hx.trans (le_max_right _ _)
  · exact (show x ≤ x^n by simpa using pow_le_pow_right₀ hx hn).trans (h.le.trans (le_max_left _ _))

theorem mem_singularBox_of_radialHeight_lt (hn : 0 < n) {T : Mat k} (ht : IsUnit T)
    {C : ℝ} (hC : radialHeight n T < C) : T ∈ singularBox k (max C 1)⁻¹ (max C 1) := by
  obtain ⟨x,hx,h⟩ := exists_pos_singularSquares ht
  rw [h.radialHeight_eq n hx] at hC
  have hn₁ (i : Fin k) : 0 ≤ (x i)^n := (pow_pos (hx i) n).le
  have hn₂ (i : Fin k) : 0 ≤ (x i)⁻¹^n := (pow_pos (inv_pos.mpr (hx i)) n).le
  refine ⟨x, ?_, h⟩
  intro i
  have hu : x i ^ n < C := lt_of_le_of_lt
    ((single_le_sum (fun j _ => hn₁ j) (mem_univ i)).trans
      (le_add_of_nonneg_right (sum_nonneg fun j _ => hn₂ j))) hC
  have hl : (x i)⁻¹ ^ n < C := lt_of_le_of_lt
    ((single_le_sum (fun j _ => hn₂ j) (mem_univ i)).trans
      (le_add_of_nonneg_left (sum_nonneg fun j _ => hn₁ j))) hC
  exact ⟨(inv_le_comm₀ (by positivity) (hx i)).mpr (le_max_of_pow_lt hn hl),
    le_max_of_pow_lt hn hu⟩

/-- A radial cutoff on invertible matrices, extended by zero. -/
def radialCutoff (n : ℕ) (C : ℝ) (T : Mat k) : ℂ :=
  if IsUnit T then (Real.smoothTransition (C - radialHeight n T) : ℂ) else 0

/-- The linear test corresponding to the degree-one cutoff. -/
def weightedRadialCutoff (n : ℕ) (C : ℝ) (T : Mat k) : ℂ :=
  normalizedWeight n T • radialCutoff n C T

theorem support_radialCutoff (k : ℕ) (hn : 0 < n) (C : ℝ) :
    Function.support (radialCutoff (k := k) n C) ⊆ singularBox k (max C 1)⁻¹ (max C 1) := by
  intro T hT
  by_cases ht : IsUnit T
  · apply mem_singularBox_of_radialHeight_lt hn ht
    by_contra! h
    exact hT (by rw [radialCutoff, ite_eq_left ht,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), Complex.ofReal_zero])
  · exact (hT (by rw [radialCutoff, ite_eq_right ht])).elim

theorem hasCompactSupport_radialCutoff (k : ℕ) (hn : 0 < n) (C : ℝ) :
    HasCompactSupport (radialCutoff (k := k) n C) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_singularBox k (by positivity) _)
    (support_radialCutoff k hn C)

theorem hasCompactSupport_weightedRadialCutoff (k : ℕ) (hn : 0 < n) (C : ℝ) :
    HasCompactSupport (weightedRadialCutoff (k := k) n C) :=
  HasCompactSupport.smul_left (f := normalizedWeight n) (hasCompactSupport_radialCutoff k hn C)

theorem radialCutoff_eventually_zero (hn : 0 < n) (C : ℝ) {T : Mat k} (ht : ¬ IsUnit T) :
    radialCutoff n C =ᶠ[𝓝 T] (fun _ => 0) := by
  have ha : 0 < (max C 1)⁻¹ := by positivity
  have ho := (isCompact_singularBox k ha (max C 1)).isClosed.isOpen_compl
  have hmem : T ∈ (singularBox k (max C 1)⁻¹ (max C 1))ᶜ :=
    fun h => ht (isUnit_of_mem_singularBox ha h)
  filter_upwards [ho.mem_nhds hmem] with Y hy
  by_contra h
  exact hy (support_radialCutoff k hn C h)

theorem contDiff_radialCutoff (k : ℕ) (hn : 0 < n) (C : ℝ) :
    ContDiff ℝ ∞ (radialCutoff (k := k) n C) := by
  rw [contDiff_iff_contDiffAt]
  intro T
  by_cases ht : IsUnit T
  · have he : ∀ᶠ Y in 𝓝 T, IsUnit Y := by
      simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at ht ⊢
      exact (continuous_id.matrix_det.continuousAt).eventually_ne ht
    have hs : ContDiffAt ℝ ∞ (fun Y : Mat k => Real.smoothTransition (C - radialHeight n Y)) T :=
      Real.smoothTransition.contDiffAt.comp T (contDiffAt_const.sub (contDiffAt_radialHeight n ht))
    apply (Complex.ofRealCLM.contDiff.contDiffAt.comp T hs).congr_of_eventuallyEq
    filter_upwards [he] with Y hy
    exact ite_eq_left hy
  · exact contDiffAt_const.congr_of_eventuallyEq (radialCutoff_eventually_zero hn C ht)

theorem contDiff_weightedRadialCutoff (k : ℕ) (hn : 0 < n) (C : ℝ) :
    ContDiff ℝ ∞ (weightedRadialCutoff (k := k) n C) := by
  rw [contDiff_iff_contDiffAt]
  intro T
  by_cases ht : IsUnit T
  · have he : ∀ i j : Fin k, ContDiffAt ℝ ∞ (fun Y : Mat k => Y i j) T := fun i j =>
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt
    exact (contDiffAt_normalizedWeight hn he ht).smul (contDiff_radialCutoff k hn C).contDiffAt
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [radialCutoff_eventually_zero hn C ht] with Y hy
    rw [weightedRadialCutoff, hy, smul_zero]

theorem radialCutoff_inv (n : ℕ) (C : ℝ) {T : Mat k} (ht : IsUnit T) :
    radialCutoff n C T⁻¹ = radialCutoff n C T := by
  rw [radialCutoff, radialCutoff, ite_eq_left (isUnit_nonsing_inv_iff.mpr ht),
    ite_eq_left ht, radialHeight_inv n ht]

theorem weightedRadialCutoff_inv (hn : 0 < n) (C : ℝ) {T : Mat k} (ht : IsUnit T) :
    weightedRadialCutoff n C T⁻¹ = weightedRadialCutoff n C T := by
  rw [weightedRadialCutoff, weightedRadialCutoff,
    normalizedWeight_inv hn ht, radialCutoff_inv n C ht]

theorem radialCutoff_mul_unitary (n : ℕ) (C : ℝ) {T : Mat k} (ht : IsUnit T) (L R : Uni k) :
    radialCutoff n C (L.val * T * R.val) = radialCutoff n C T := by
  obtain ⟨x,hx,h⟩ := exists_pos_singularSquares ht
  rw [radialCutoff, radialCutoff, ite_eq_left ((h.mul_unitary L R).isUnit hx), ite_eq_left ht,
    radialHeight_mul_unitary n ht]

theorem weightedRadialCutoff_mul_unitary (hn : 0 < n) (C : ℝ) {T : Mat k}
    (ht : IsUnit T) (L R : Uni k) :
    weightedRadialCutoff n C (L.val * T * R.val) = weightedRadialCutoff n C T := by
  rw [weightedRadialCutoff, weightedRadialCutoff,
    normalizedWeight_mul_unitary hn ht, radialCutoff_mul_unitary n C ht]

theorem radialCutoff_nonneg (n : ℕ) (C : ℝ) {T : Mat k} (ht : IsUnit T) :
    0 ≤ (radialCutoff n C T).re ∧ (radialCutoff n C T).im = 0 := by
  rw [radialCutoff, ite_eq_left ht]
  exact ⟨Real.smoothTransition.nonneg _, rfl⟩

theorem weightedRadialCutoff_nonneg (hn : 0 < n) (C : ℝ) {T : Mat k} (ht : IsUnit T) :
    0 ≤ (weightedRadialCutoff n C T).re ∧ (weightedRadialCutoff n C T).im = 0 := by
  obtain ⟨hr,hi⟩ := radialCutoff_nonneg n C ht
  simpa [weightedRadialCutoff, Complex.real_smul, hi] using
    mul_nonneg (normalizedWeight_pos hn ht).le hr

theorem radialCutoff_pos (n : ℕ) {C : ℝ} {T : Mat k} (ht : IsUnit T) (hC : radialHeight n T < C) :
    0 < (radialCutoff n C T).re := by
  rw [radialCutoff, ite_eq_left ht]
  exact Real.smoothTransition.pos_of_pos (sub_pos.mpr hC)

theorem weightedRadialCutoff_pos (hn : 0 < n) {C : ℝ} {T : Mat k} (ht : IsUnit T)
    (hC : radialHeight n T < C) : 0 < (weightedRadialCutoff n C T).re := by
  simpa [weightedRadialCutoff, Complex.real_smul] using
    mul_pos (normalizedWeight_pos hn ht) (radialCutoff_pos n ht hC)

theorem abelIntegral_weightedRadialCutoff (hn : 0 < n) (C : ℝ) {a : Fin k → ℂ} (ha : ∀ i, a i ≠ 0) :
    abelIntegral a (weightedRadialCutoff n C) = abelIntegral (a^n) (radialCutoff 1 C) := by
  apply abelIntegral_pow hn ha (contDiff_weightedRadialCutoff k hn C).continuous
    (hasCompactSupport_weightedRadialCutoff k hn C) (contDiff_radialCutoff k one_pos C).continuous
    (hasCompactSupport_radialCutoff k one_pos C)
  intro T S x _ hx hT hS
  rw [weightedRadialCutoff, radialCutoff, radialCutoff, ite_eq_left (hT.isUnit hx),
    ite_eq_left (hS.isUnit (fun i => pow_pos (hx i) n)), radialHeight_transfer n hx hT hS]

end Langlands.KazhdanPatterson.KPArchRadial
