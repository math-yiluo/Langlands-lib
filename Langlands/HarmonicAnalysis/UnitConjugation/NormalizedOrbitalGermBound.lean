import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentGermExpansion
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Normalized bounds from the nilpotent germ expansion -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology

namespace Langlands.HarmonicAnalysis.UnitConjugation

variable {F A : Type*} [NontriviallyNormedField F] [NormedRing A] [NormedAlgebra F A]

omit [NormedRing A] [NormedAlgebra F A] in
/-- A nonzero vector in the radius `r` ball is a nonnegative power of a fixed
contracting scalar times a vector in the annulus with radii `r * ‖p‖` and `r`. -/
theorem exists_pow_smul_from_annulus {E : Type*} [NormedAddCommGroup E] [NormedSpace F E]
    {p : F} (hp : p ≠ 0) (hp' : ‖p‖ < 1) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : x ≠ 0) (hxr : ‖x‖ ≤ r) :
    ∃ (n : ℕ) (y : E), r * ‖p‖ < ‖y‖ ∧ ‖y‖ ≤ r ∧ p ^ n • y = x := by
  have hp₀ : 0 < ‖p‖ := norm_pos_iff.mpr hp
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near_of_lt_one
    (div_pos (norm_pos_iff.mpr hx) hr) ((div_le_one hr).mpr hxr) hp₀ hp'
  have hn : 0 < ‖p‖ ^ n := pow_pos hp₀ n
  let y := p⁻¹ ^ n • x
  have hy : ‖y‖ = ‖x‖ / ‖p‖ ^ n := by
    rw [norm_smul, norm_pow, norm_inv, inv_pow, div_eq_inv_mul]
  refine ⟨n, y, ?_, ?_, ?_⟩
  · rw [hy, lt_div_iff₀ hn]
    convert (lt_div_iff₀ hr).mp hl using 1
    rw [pow_succ]
    ring
  · rw [hy, div_le_iff₀ hn, mul_comm]
    exact (div_le_iff₀ hr).mp hu
  · change p ^ n • (p⁻¹ ^ n • x) = x
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hp, one_pow, one_smul]

/-- Every test has a bound for its weighted distribution values on a punctured neighborhood
of zero within the parameter set. -/
def NearZeroNormalizedOrbitalBoundStatement {A : Type*} [NormedRing A] [MeasurableSpace Aˣ]
    [BorelSpace Aˣ] (S : Set A) (R : A → Distribution A) (weight : A → ℝ) : Prop :=
  ∀ f : SchwartzBruhat A, ∃ r b : ℝ, 0 < r ∧ 0 ≤ b ∧
    ∀ x ∈ S, x ≠ 0 → ‖x‖ ≤ r → weight x * ‖R x f‖ ≤ b

variable [CompleteSpace F] [FiniteDimensional F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- If the normalization degree dominates the nilpotent orbital degrees, annulus bounds
propagate to zero by the finite-test germ expansion and square dilation. The distributions
are indexed by a dilation-invariant set, with each distribution supported on the closure of
its parameter's orbit. -/
theorem nearZeroNormalizedOrbitalBound
    (hG : NilpotentGermExpansionStatement F A) {S : Set A} (R : A → Distribution A)
    (hR : ∀ x ∈ S, R x ∈ invariantSupportedIn {x}) (weight : A → ℝ)
    (hw₀ : ∀ x ∈ S, 0 ≤ weight x) (t : Fˣ) (ht : ‖(t : F)‖ < 1)
    {a : ℝ} (ha₀ : 0 < a) (ha : a ≤ 1) (d : ℕ)
    (hS : ∀ x, (t : F) ^ 2 • x ∈ S ↔ x ∈ S)
    (hscale : ∀ x ∈ S, ∀ f, R ((t : F) ^ 2 • x) f = R x (scalarDilation (t⁻¹ ^ 2) f))
    (hw : ∀ x ∈ S, weight ((t : F) ^ 2 • x) = a ^ d * weight x)
    (hhom : ∀ L ∈ nilpotentOrbitals A, ∃ e : ℕ, e ≤ d ∧
      ∀ f, L (scalarDilation (t⁻¹ ^ 2) f) = ((a⁻¹ : ℝ) : ℂ) ^ e * L f)
    (hAnnulus : ∀ (f : SchwartzBruhat A) {r : ℝ}, 0 < r → ∃ b : ℝ, 0 ≤ b ∧
      ∀ x ∈ S, r * ‖(t : F) ^ 2‖ < ‖x‖ → ‖x‖ ≤ r → weight x * ‖R x f‖ ≤ b) :
    NearZeroNormalizedOrbitalBoundStatement S R weight := by
  classical
  intro f
  let p : F := (t : F) ^ 2
  have hp : p ≠ 0 := pow_ne_zero _ (Units.ne_zero t)
  have hp' : ‖p‖ < 1 := by
    rw [show p = (t : F) ^ 2 from rfl, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht (by decide)
  obtain ⟨n, L, e, hL, he, hExp⟩ := hG
  choose degree hdegree hhomL using fun i => hhom (L i) (hL i)
  obtain ⟨V, hV, hV₀, hVexp⟩ := hExp f
  choose W hW hW₀ hWexp using fun i => hExp (scalarDilation (t⁻¹ ^ 2) (e i))
  let χ := leftRegularCoefficients F (R := A)
  let U := χ ⁻¹' (V ∩ ⋂ i, W i)
  have hUo : IsOpen U := (hV.inter (isOpen_iInter_of_finite hW)).preimage
    continuous_leftRegularCoefficients
  have hU₀ : (0 : A) ∈ U := by
    have hz : χ 0 = 0 := (leftRegularCoefficients_eq_zero_iff _).mpr ⟨1, by simp⟩
    exact show χ 0 ∈ V ∩ ⋂ i, W i by rw [hz]; exact ⟨hV₀, mem_iInter.mpr hW₀⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hU₀)
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hrU (x : A) (hx : ‖x‖ ≤ r) : χ x ∈ V ∩ ⋂ i, W i := by
    apply hρU
    rw [Metric.mem_ball, dist_zero_right]
    exact hx.trans_lt (half_lt_self hρ)
  have hmem {x : A} (hx : x ∈ S) (P : Set (Fin (Module.finrank F A) → F))
      (hP : χ x ∈ P) : R x ∈ invariantSupportedIn (χ ⁻¹' P) :=
    invariantSupportedIn_mono
      (show ({x} : Set A) ⊆ χ ⁻¹' P from singleton_subset_iff.mpr hP) (hR x hx)
  have hstep (x : A) (hx : x ∈ S) (hxr : ‖x‖ ≤ r) (i : Fin n) :
      weight (p • x) * ‖R (p • x) (e i)‖ ≤ weight x * ‖R x (e i)‖ := by
    have h := hWexp i (R x) (hmem hx _ (mem_iInter.mp (hrU x hxr).2 i))
    have hrec : R (p • x) (e i) = ((a⁻¹ : ℝ) : ℂ) ^ degree i * R x (e i) := by
      rw [hscale x hx, h]
      simp only [hhomL, he, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hfactor : a ^ d * a⁻¹ ^ degree i = a ^ (d - degree i) := by
      rw [inv_pow, pow_sub₀ a ha₀.ne' (hdegree i)]
    rw [show weight (p • x) = a ^ d * weight x from hw x hx, hrec, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha₀),
      mul_mul_mul_comm (a ^ d), hfactor]
    calc
      _ ≤ 1 * (weight x * ‖R x (e i)‖) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ ha₀.le ha) (mul_nonneg (hw₀ x hx) (norm_nonneg _))
      _ = _ := one_mul _
  choose b hb₀ hb using fun i => hAnnulus (e i) hr
  refine ⟨r, ∑ i, ‖L i f‖ * b i, hr, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hb₀ i)
  · intro x hx hx₀ hxr
    obtain ⟨k, y, hy₁, hy₂, hxy⟩ := exists_pow_smul_from_annulus hp hp' hr hx₀ hxr
    have hSpow (j : ℕ) : p ^ j • y ∈ S ↔ y ∈ S := by
      induction j with
      | zero => rw [pow_zero, one_smul]
      | succ j ih => rw [pow_succ', mul_smul, hS, ih]
    have hyS : y ∈ S := (hSpow k).mp (hxy ▸ hx)
    have hn (j : ℕ) : ‖p ^ j • y‖ ≤ r := by
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp'.le)).trans hy₂
    have hiter (j : ℕ) (i : Fin n) : weight (p ^ j • y) * ‖R (p ^ j • y) (e i)‖ ≤ b i := by
      induction j with
      | zero => simpa only [pow_zero, one_smul] using hb i y hyS hy₁ hy₂
      | succ j ih =>
        rw [pow_succ', mul_smul]
        exact (hstep _ ((hSpow j).mpr hyS) (hn j) i).trans ih
    rw [hVexp (R x) (hmem hx V (hrU x hxr).1)]
    calc
      _ ≤ weight x * ∑ i, ‖L i f * R x (e i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw₀ x hx)
      _ = ∑ i, ‖L i f‖ * (weight x * ‖R x (e i)‖) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul, mul_left_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hxy ▸ hiter k i) (norm_nonneg _)

end Langlands.HarmonicAnalysis.UnitConjugation
