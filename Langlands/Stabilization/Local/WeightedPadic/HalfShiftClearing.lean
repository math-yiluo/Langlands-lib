import Langlands.Stabilization.Local.WeightedPadic.RayLaurent
import Langlands.Stabilization.Local.WeightedReal.RegularWeightProof

/-! # Cancellation of a common root factor in the half-shift chamber -/

noncomputable section
open Classical Filter Topology
open scoped ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GMFamily TraceFormula.Ordinary.WeightedCharacter WeightedReal.RegularWeight
open BanachWeight

namespace HalfShift

private theorem inv_on_image {A : Type*} [Ring A] [Algebra ℂ A]
    {B W : A} {a m : ℂ} (hB : IsUnit B) (ha : a ≠ 0) (hm : m • (B * W) = a • W) :
    Ring.inverse B * W = (a⁻¹ * m) • W := by
  apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hB).mpr
  rw [mul_smul_comm, mul_smul, hm, inv_smul_smul₀ ha]

/-- Cancellation uses the two inverse return laws on the same mixed product. -/
theorem cancel {A : Type*} [Ring A] [Algebra ℂ A]
    {B C X W N : A} {a b c m n : ℂ} (hB : IsUnit B) (hC : IsUnit C)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx : B * X = W) (hw : W = b • N)
    (hm : m • (B * W) = a • W) (hn : n • (C * W) = c • W) :
    (b⁻¹ * c) • ((B * Ring.inverse C) * X) = n • N := by
  have hX : X = (a⁻¹ * m) • W := by
    rw [← inv_on_image hB ha hm, ← hx, Ring.inverse_mul_cancel_left _ _ hB]
  have commute : Ring.inverse C * X = (c⁻¹ * n) • X := by
    rw [hX, mul_smul_comm, inv_on_image hC hc hn, smul_comm]
  rw [mul_assoc, commute, mul_smul_comm, hx, hw, smul_smul, smul_smul]
  congr 1
  field_simp

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B}

def factors (a : Submodule ℝ B) (R P : Finset B) (f : B → ℝ → ℂ) (l : StrongDual ℝ a) : ℂ :=
  ∏ α ∈ R, if α ∈ P then f α (l (restrictedRoot a α)) else 1

theorem factors_half {P : Finset B} {f : B → ℝ → ℂ} (hf : ∀ α ∈ R, f α 0 = 1)
    (l : StrongDual ℝ a) {x y z : ℂ} (hx : x ≠ 0) (hy : y = x * factors a R P f l)
    (hz : z = x * factors a R P f ((2 : ℝ)⁻¹ • l)) :
    factors a R P (fun α => halfCorrection (f α)) l = (x * y)⁻¹ * z ^ 2 := by
  have hh : factors a R P (fun α => halfCorrection (f α)) l =
      (factors a R P f l)⁻¹ * (factors a R P f ((2 : ℝ)⁻¹ • l)) ^ 2 := by
    unfold factors
    rw [← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro α hα
    by_cases h : α ∈ P
    · simp [h, halfCorrection, hf α hα, div_eq_inv_mul]
    · simp [h]
  rw [hh, hy, hz, ← mul_assoc x x, ← sq, mul_pow, mul_inv, mul_mul_mul_comm,
    inv_mul_cancel₀ (pow_ne_zero 2 hx), one_mul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {c : Finset B → StrongDual ℝ a → V}

private theorem scalar_germ (hc : SmoothGerm R a c) (L : StrongDual ℂ V) :
    IsFamilyGerm R a (fun P l => L (c P l)) := by
  obtain ⟨r, hr, hb⟩ := (Metric.nhds_basis_closedBall (x := (0 : StrongDual ℝ a))).eventually_iff.mp hc
  let b : ContDiffBump (0 : StrongDual ℝ a) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hz (l : StrongDual ℝ a) (h : l ∉ Metric.closedBall 0 r) : b l = 0 :=
    b.zero_of_le_dist (not_le.mp (mt Metric.mem_closedBall.mpr h)).le
  refine ⟨fun P l => b l • L (c P l), ⟨?_, ?_⟩, ?_⟩
  · intro P hP
    apply contDiff_iff_contDiffAt.mpr
    intro l
    by_cases h : l ∈ Metric.closedBall 0 r
    · exact b.contDiffAt.smul ((L.restrictScalars ℝ).contDiff.contDiffAt.comp l ((hb h).1 P hP))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with x hx
    simp only [hz x hx, zero_smul]
  · intro P hP Q hQ v hv l hl
    by_cases h : l ∈ Metric.closedBall 0 r
    · exact congrArg (fun u => b l • L u) ((hb h).2 P hP Q hQ v hv hl)
    · simp only [hz l h, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with l hl
    intro P _
    simp [show b l = 1 from hl]

/-- Testing the chamber against a functional after any fixed right factor
preserves the weighted limit under the product of half corrections. -/
theorem corrected (hR : IsRootSet R) (ha : IsLeviSpace R a) (hc : SmoothGerm R a c)
    {z : V} (hw : Tendsto (weightedSum R a c) (𝓝[regular R a] 0) (𝓝 z))
    {f : B → ℝ → ℂ} (hf : ∀ α ∈ R, f α 0 = 1 ∧ DifferentiableAt ℝ (f α) 0)
    (L : StrongDual ℂ V) :
    HasWeight R a (fun P l => factors a R P (fun α => halfCorrection (f α)) l * L (c P l)) (L z) := by
  have h : HasWeight R a (fun P l => L (c P l)) (L z) := by
    apply ((L.continuous.tendsto z).comp hw).congr
    exact fun l => map_weightedSum R a c L l
  apply h.correct_of_deriv_zero hR ha (scalar_germ hc L) (Finset.Subset.refl R)
    (fun α => halfCorrection (f α))
  exact fun α hα => (correction_jets (by rw [(hf α hα).1]; exact one_ne_zero) (hf α hα).2).1

end HalfShift

end Langlands.Stabilization.Local.WeightedPadic
