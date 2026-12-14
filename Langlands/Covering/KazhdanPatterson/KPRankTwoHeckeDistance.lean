import Langlands.Covering.KazhdanPatterson.KPSphericalContinuousLines
import Langlands.Covering.KazhdanPatterson.KPSphericalPolynomialBound
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Polynomial
open scoped ComplexConjugate

private theorem quadratic_cos_countable {A ω : ℝ} (hA : A ≠ 0) (hω : ω ≠ 0)
    (B C θ y : ℝ) :
    Set.Countable {s : ℝ | A * Real.cos (ω * s + θ) ^ 2 + B * Real.cos (ω * s + θ) + C = y} := by
  let r (s : ℝ) := Real.cos (ω * s + θ)
  by_cases h : ∃ t, A * r t ^ 2 + B * r t + C = y
  · obtain ⟨t, ht⟩ := h
    apply ((countable_cosine_fibre one_ne_zero hω 0 θ (r t)).union
      (countable_cosine_fibre one_ne_zero hω 0 θ (-B / A - r t))).mono
    intro s hs
    change A * r s ^ 2 + B * r s + C = y at hs
    have he : (r s - r t) * (A * (r s + r t) + B) = 0 := by linear_combination hs - ht
    simp only [Set.mem_union, Set.mem_ofPred_eq, one_mul, zero_add]
    rcases mul_eq_zero.mp he with h | h
    · exact .inl (sub_eq_zero.mp h)
    · right
      change r s = _
      rw [eq_sub_iff_add_eq, eq_div_iff hA]
      linarith
  · exact Set.countable_empty.mono fun s hs => h ⟨s, hs⟩

/-- Squared distance from a fixed pair of scalars, divided by a common scale. -/
def kpHeckeDistance (M : ℝ) (a b z w : ℂ) : ℝ :=
  (‖z - a‖ ^ 2 + ‖w - b‖ ^ 2) / M

theorem kpHeckeDistance_zero {M : ℝ} (hM : 0 < M) (a b z w : ℂ) :
    kpHeckeDistance M a b z w = 0 ↔ z = a ∧ w = b := by
  simp [kpHeckeDistance, div_eq_zero_iff, hM.ne', add_eq_zero_iff_of_nonneg
    (sq_nonneg ‖z - a‖) (sq_nonneg ‖w - b‖), sub_eq_zero]

theorem kpHeckeDistance_countable {M ω : ℝ} (hM : 0 < M) (hω : ω ≠ 0)
    {d : ℂ} (hd : d ≠ 0) (a b w : ℂ) (θ y : ℝ) :
    Set.Countable {s : ℝ | kpHeckeDistance M a b (d * Real.cos (ω * s + θ)) w = y} := by
  apply (quadratic_cos_countable (A := ‖d‖ ^ 2) (by positivity) hω
    (-2 * (d.re * a.re + d.im * a.im)) (‖a‖ ^ 2 + ‖w - b‖ ^ 2) θ (y * M)).mono
  intro s hs
  simp only [Set.mem_ofPred_eq, kpHeckeDistance, div_eq_iff hM.ne'] at hs ⊢
  rw [← hs]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem kpHeckeDistance_mem {M : ℝ} (hM : 0 < M) {a b z w : ℂ}
    (h : ‖z - a‖ ^ 2 + ‖w - b‖ ^ 2 ≤ M) :
    kpHeckeDistance M a b z w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold kpHeckeDistance
  exact ⟨by positivity, (div_le_one hM).mpr h⟩

variable {H : Type*} [Ring H] [Algebra ℂ H] [Star H]

/-- A test in the two generators and their adjoints, with target values `a,b`. -/
def kpHeckeDistanceTest (M : ℝ) (a b : ℂ) (U V : H) (Q : ℝ[X]) : H :=
  let D := fun (T : H) (c : ℂ) => (T - algebraMap ℂ H c) * (star T - algebraMap ℂ H (conj c))
  Q.eval₂ ((algebraMap ℂ H).comp Complex.ofRealHom) ((M : ℂ)⁻¹ • (D U a + D V b))

theorem kpHeckeDistanceTest_eval (M : ℝ) (a b : ℂ) (U V : H) (Q : ℝ[X])
    (χ : H →ₐ[ℂ] ℂ) (hU : χ (star U) = conj (χ U)) (hV : χ (star V) = conj (χ V)) :
    χ (kpHeckeDistanceTest M a b U V Q) =
      Complex.ofReal (Q.eval (kpHeckeDistance M a b (χ U) (χ V))) := by
  let f := (algebraMap ℂ H).comp Complex.ofRealHom
  have hf : χ.toRingHom.comp f = Complex.ofRealHom := by ext x; exact χ.commutes _
  let D := fun (T : H) (c : ℂ) => (T - algebraMap ℂ H c) * (star T - algebraMap ℂ H (conj c))
  have he (T : H) (c : ℂ) (hT : χ (star T) = conj (χ T)) :
      χ (D T c) = (‖χ T - c‖ ^ 2 : ℝ) := by
    simp only [D, map_mul, map_sub, χ.commutes, Algebra.algebraMap_self_apply, hT]
    rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let X := (M : ℂ)⁻¹ • (D U a + D V b)
  have hX : χ.toRingHom X = Complex.ofRealHom (kpHeckeDistance M a b (χ U) (χ V)) := by
    change χ X = Complex.ofReal _
    unfold X
    rw [map_smul, map_add, he U a hU, he V b hV, smul_eq_mul,
      kpHeckeDistance, Complex.ofReal_div, Complex.ofReal_add, div_eq_mul_inv, mul_comm]
  change χ.toRingHom (Q.eval₂ f X) = _
  rw [Q.hom_eval₂, hf, hX, eval₂_at_apply]
  rfl

/-- The direct comparison in one variable implies the polynomial bound.
The second generator may have a different value on each continuous line. -/
theorem kpHeckeDistance_bound {I L : Type} {M : ℝ} (hM : 0 < M)
    (U V : H) (χ : I → H →ₐ[ℂ] ℂ) (τ : H →ₐ[ℂ] ℂ) (ρ : L → ℝ → H →ₐ[ℂ] ℂ)
    (hχ : ∀ i, χ i (star U) = conj (χ i U) ∧ χ i (star V) = conj (χ i V))
    (hτ : τ (star U) = conj (τ U) ∧ τ (star V) = conj (τ V))
    (hρ : ∀ l s, ρ l s (star U) = conj (ρ l s U) ∧ ρ l s (star V) = conj (ρ l s V))
    (hu : ∀ l, ∃ (d w : ℂ) (ω θ : ℝ), d ≠ 0 ∧ ω ≠ 0 ∧
      ∀ s, ρ l s U = d * Real.cos (ω * s + θ) ∧ ρ l s V = w)
    (hr : ∀ l s, ‖ρ l s U - τ U‖ ^ 2 + ‖ρ l s V - τ V‖ ^ 2 ≤ M)
    (c : I → ℂ) (b : ℂ) (d : L → ℝ → ℂ) (hc : Summable c)
    (hd : ∀ l, Integrable (d l)) (hs : Summable fun l => ∫ s, ‖d l s‖)
    (he : ∀ f : H, HasSum (fun l => ∫ s, ρ l s f * d l s)
      ((∑' i, χ i f * c i) - τ f * b)) :
    KPSphericalPolynomialBound (fun i => kpHeckeDistance M (τ U) (τ V) (χ i U) (χ i V)) 0 c b := by
  let u (l : L) (s : ℝ) := kpHeckeDistance M (τ U) (τ V) (ρ l s U) (ρ l s V)
  refine ⟨hc, exists_polynomial_majorant_of_lines u d ?_ (fun l s => kpHeckeDistance_mem hM
    (hr l s)) ?_ hd hs ?_⟩
  · intro l
    obtain ⟨z, w, ω, θ, -, -, h⟩ := hu l
    dsimp only [u, kpHeckeDistance]
    simp_rw [fun s => (h s).1, fun s => (h s).2]
    fun_prop
  · intro l y
    obtain ⟨z, w, ω, θ, hz, hω, h⟩ := hu l
    dsimp only [u]
    simp_rw [fun s => (h s).1, fun s => (h s).2]
    exact (kpHeckeDistance_countable hM hω hz _ _ w θ y).measure_zero _
  · intro Q
    have Hf := he (kpHeckeDistanceTest M (τ U) (τ V) U V Q)
    simp_rw [fun l s => kpHeckeDistanceTest_eval M (τ U) (τ V) U V Q (ρ l s)
      (hρ l s).1 (hρ l s).2,
      fun i => kpHeckeDistanceTest_eval M (τ U) (τ V) U V Q (χ i) (hχ i).1 (hχ i).2,
      kpHeckeDistanceTest_eval M (τ U) (τ V) U V Q τ hτ.1 hτ.2,
      (kpHeckeDistance_zero hM (τ U) (τ V) _ _).mpr ⟨rfl, rfl⟩,
      ← Complex.real_smul] at Hf
    exact Hf

end Langlands.KazhdanPatterson
