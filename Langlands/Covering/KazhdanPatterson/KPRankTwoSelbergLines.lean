import Langlands.Covering.KazhdanPatterson.KPRankTwoSatakeMoments
import Langlands.Covering.KazhdanPatterson.KPRankTwoSelbergComparison

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.RankTwoMoments

open MeasureTheory MeasureTheory.Measure Langlands.Automorphic Langlands.BaseChange
open Langlands.Correspondence Langlands.Unramified
open scoped ComplexConjugate

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {W I L : Type}

/-- The two inducing parameters have unit modulus and opposite varying phases
up to a common constant of modulus one. -/
def UnitaryLine (v : ℝ → Pair) : Prop :=
  ∃ (δ : ℂ) (ω θ : ℝ), ‖δ‖ = 1 ∧ ω ≠ 0 ∧ ∀ s,
    (v s 0 : ℂ) = δ * Complex.exp (↑(ω*s+θ) * Complex.I) ∧
    (v s 1 : ℂ) = δ * Complex.exp (-↑(ω*s+θ) * Complex.I)

theorem UnitaryLine.values {v : ℝ → Pair} (h : UnitaryLine v) :
    ∃ (δ : ℂ) (ω θ : ℝ), ‖δ‖ = 1 ∧ ω ≠ 0 ∧ ∀ s,
      trace (v s) = (2 * δ) * Real.cos (ω*s+θ) ∧ det (v s) = δ ^ 2 := by
  obtain ⟨δ, ω, θ, hδ, hω, hv⟩ := h
  refine ⟨δ, ω, θ, hδ, hω, fun s => ?_⟩
  unfold trace det
  rw [(hv s).1, (hv s).2]
  constructor
  · rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg, Complex.ofReal_cos]
    ring
  · rw [mul_mul_mul_comm, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    ring

theorem UnitaryLine.bounds {v : ℝ → Pair} (h : UnitaryLine v) (s : ℝ) :
    Hermitian (v s) ∧ ‖trace (v s)‖ ≤ 2 := by
  obtain ⟨δ, ω, θ, hδ, _, hval⟩ := h.values
  unfold Hermitian
  rw [(hval s).1, (hval s).2]
  have he : conj δ * δ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hδ]
    norm_num
  constructor
  · constructor
    · simp [norm_pow, hδ]
    · rw [map_mul, map_mul, map_ofNat, Complex.conj_ofReal]
      conv_rhs => rw [← one_mul (2 * δ * _), ← he]
      ring
  · rw [norm_mul, norm_mul, hδ, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.abs_cos_le_one (ω*s+θ)]

variable {z : I → W → Pair} {y : W → Pair} {v : L → ℝ → W → Pair}
    {c : I → ℂ} {b : ℂ} {d : L → ℝ → ℂ}

private def Regular (v : L → ℝ → W → Pair) (a : (W → Pair) → ℂ) : Prop :=
  (∀ l, Continuous fun s => a (v l s)) ∧ ∃ C : ℝ, ∀ l s, ‖a (v l s)‖ ≤ C

private theorem Regular.weight {a : (W → Pair) → ℂ} (ha : Regular v a)
    (hd : ∀ l, Integrable (d l)) (hs : Summable fun l => ∫ s, ‖d l s‖) :
    (∀ l, Integrable fun s => a (v l s) * d l s) ∧
    Summable fun l => ∫ s, ‖a (v l s) * d l s‖ := by
  obtain ⟨hc, C, hC⟩ := ha
  have hb (l : L) (s : ℝ) : ‖a (v l s) * d l s‖ ≤ C * ‖d l s‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC l s) (norm_nonneg _)
  have hi (l : L) : Integrable fun s => a (v l s) * d l s :=
    ((hd l).norm.const_mul C).mono' ((hc l).aestronglyMeasurable.mul (hd l).aestronglyMeasurable)
      (ae_of_all _ (hb l))
  refine ⟨hi, Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    (hs.mul_left C)⟩
  intro l
  rw [← integral_const_mul]
  exact integral_mono (hi l).norm ((hd l).norm.const_mul C) (hb l)

private theorem word_bound (R : W → ℝ) (l : List (W × ℕ × ℤ)) :
    ∃ B : ℝ, ∀ u : W → Pair, (∀ w, Hermitian (u w) ∧ ‖trace (u w)‖ ≤ R w) → ‖word l u‖ ≤ B := by
  induction l with
  | nil => exact ⟨1, by simp [word]⟩
  | cons a l ih =>
    obtain ⟨w,m,k⟩ := a
    obtain ⟨B,hB⟩ := ih
    refine ⟨R w ^ m * B, fun u hu => ?_⟩
    change ‖trace (u w) ^ m * det (u w) ^ k * word l u‖ ≤ _
    rw [norm_mul, norm_mul, norm_zpow, (hu w).1.1, one_zpow, mul_one, norm_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hu w).2 m
    exact mul_le_mul h (hB _ hu) (norm_nonneg _) ((pow_nonneg (norm_nonneg _) _).trans h)

private theorem regular_word (hv : ∀ l w, UnitaryLine fun s => v l s w)
    (l : List (W × ℕ × ℤ)) : Regular v (word l) := by
  obtain ⟨B, hB⟩ := word_bound (fun _ => 2) l
  refine ⟨fun i => ?_, B, fun i s => hB _ fun w => (hv i w).bounds s⟩
  clear hB
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    obtain ⟨w,m,k⟩ := a
    obtain ⟨δ, ω, θ, _, _, h⟩ := (hv i w).values
    change Continuous (fun s => trace (v i s w) ^ m * det (v i s w) ^ k * word l (v i s))
    apply Continuous.mul _ ih
    simp_rw [fun s => (h s).1, fun s => (h s).2]
    fun_prop

private def Balance (z : I → W → Pair) (y : W → Pair) (v : L → ℝ → W → Pair)
    (c : I → ℂ) (b : ℂ) (d : L → ℝ → ℂ) (a : (W → Pair) → ℂ) : Prop :=
  Regular v a ∧ Summable (fun i => a (z i) * c i) ∧
    HasSum (fun l => ∫ s, a (v l s) * d l s) ((∑' i, a (z i) * c i) - a y * b)

private theorem Balance.add (hd : ∀ l, Integrable (d l)) (hs : Summable fun l => ∫ s, ‖d l s‖)
    (a e : (W → Pair) → ℂ) (ha : Balance z y v c b d a) (he : Balance z y v c b d e) :
    Balance z y v c b d (fun x => a x + e x) := by
  obtain ⟨A,hA⟩ := ha.1.2
  obtain ⟨B,hB⟩ := he.1.2
  refine ⟨⟨fun l => (ha.1.1 l).add (he.1.1 l), A+B, fun l s =>
    (norm_add_le _ _).trans (add_le_add (hA l s) (hB l s))⟩, ?_, ?_⟩
  · simp only [add_mul]
    exact ha.2.1.add he.2.1
  · simp only [add_mul, integral_add ((ha.1.weight hd hs).1 _) ((he.1.weight hd hs).1 _),
      ha.2.1.tsum_add he.2.1, add_sub_add_comm]
    exact ha.2.2.add he.2.2

private theorem Balance.scale (u : ℂ) (a : (W → Pair) → ℂ) (ha : Balance z y v c b d a) :
    Balance z y v c b d (fun x => u * a x) := by
  obtain ⟨A,hA⟩ := ha.1.2
  refine ⟨⟨fun l => continuous_const.mul (ha.1.1 l), ‖u‖ * A, fun l s => ?_⟩, ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hA l s) (norm_nonneg _)
  · simp only [mul_assoc]
    exact ha.2.1.mul_left _
  · simp only [mul_assoc, integral_const_mul, tsum_mul_left, ← mul_sub]
    exact ha.2.2.mul_left _

/-- A trace difference on mixed moments with the inducing lines retained. -/
def LineMoments (z : I → W → Pair) (y : W → Pair) (c : I → ℂ) (b : ℂ) : Prop :=
  Summable c ∧ ∃ (L : Type) (v : L → ℝ → W → Pair) (d : L → ℝ → ℂ),
    (∀ l w, UnitaryLine fun s => v l s w) ∧ (∀ l, Integrable (d l)) ∧
    (Summable fun l => ∫ s, ‖d l s‖) ∧ ∀ l : List (W × ℕ × ℤ),
      (∑' i, word l (z i) * c i) - word l y * b = ∑' j, ∫ s, word l (v j s) * d j s

/-- Common squared distance bound including the unitary inducing lines. -/
def radius (R : ℝ) (t : Pair) : ℝ :=
  (|R| + 2 + ‖trace t‖) ^ 2 + (1 + ‖det t‖) ^ 2

theorem radius_pos (R : ℝ) (t : Pair) : 0 < radius R t := by
  unfold radius
  positivity

variable {p : ℕ} [Fact p.Prime]
local instance linesInvInvariant (F : PadicField.{0} p) (r : ℕ) :
    IsInvInvariant (sphericalHaar F r) := sphericalHaar_isInvInvariant F r
local instance linesRightInvariant (F : PadicField.{0} p) (r : ℕ) :
    IsMulRightInvariant (sphericalHaar F r) := by
  rw [sphericalHaar_eq_generalLinearHaar F r]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier r

theorem le_radius (F : PadicField.{0} p) (R : ℝ) (t u : Pair) (hu : Hermitian u)
    (hb : ‖trace u‖ ≤ |R| + 2) :
    ‖eval F u (U F) - eval F t (U F)‖ ^ 2 + ‖eval F u (D F) - eval F t (D F)‖ ^ 2 ≤ radius R t := by
  rw [eval_U, eval_U, eval_D, eval_D]
  apply add_le_add
  · exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_left hb _)) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by rw [hu.1])) 2

set_option maxHeartbeats 1000000 in
/-- Extend the scalar identities to arbitrary spherical insertions and one free test. -/
theorem LineMoments.insertions (h : LineMoments z y c b) {R : W → ℝ}
    (hz : ∀ i w, Hermitian (z i w) ∧ ‖trace (z i w)‖ ≤ R w)
    {q : W → ℕ} [∀ w, Fact (q w).Prime] (E : ∀ w, PadicField.{0} (q w))
    (w₀ : W) (T : Finset W) (f : ∀ w, SphericalHeckeAlgebra (E w) 1) :
    let A := fun i => (∏ w ∈ T, eval (E w) (z i w) (f w)) * c i
    let B := (∏ w ∈ T, eval (E w) (y w) (f w)) * b
    Summable A ∧ (∀ g, Summable fun i => eval (E w₀) (z i w₀) g * A i) ∧
    KPIntertwiningLines (U (E w₀)) (D (E w₀)) (eval (E w₀) (y w₀)) (radius (R w₀) (y w₀))
      (fun g => (∑' i, eval (E w₀) (z i w₀) g * A i) - eval (E w₀) (y w₀) g * B) := by
  obtain ⟨hc, L, v, d, hv, hd, hs, he⟩ := h
  have hw (l : List (W × ℕ × ℤ)) : Balance z y v c b d (word l) := by
    have hr := regular_word hv l
    refine ⟨hr, ?_, ?_⟩
    · obtain ⟨B,hB⟩ := word_bound R l
      apply Summable.of_norm_bounded (hc.norm.mul_left B)
      intro i
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _ (hz i)) (norm_nonneg _)
    · rw [he l]
      exact (Summable.of_norm_bounded (hr.weight hd hs).2
        (fun _ => norm_integral_le_integral_norm _)).hasSum
  have hf := spherical_tests _ (Balance.add hd hs) Balance.scale E hw T f
  have hg := spherical_tests_mul _ (Balance.add hd hs) Balance.scale E hw T f w₀
  obtain ⟨hi,hs'⟩ := hf.1.weight hd hs
  refine ⟨hf.2.1, fun g => ?_, L, fun l s => eval (E w₀) (v l s w₀),
    fun l s => (∏ w ∈ T, eval (E w) (v l s w) (f w)) * d l s, ?_, ?_, ?_, hi, hs', ?_⟩
  · simpa only [mul_assoc] using (hg g).2.1
  · intro l s
    have hu := ((hv l w₀).bounds s).1
    exact ⟨eval_star _ hu _, eval_star _ hu _⟩
  · intro l
    obtain ⟨δ, ω, θ, hδ, hω, hval⟩ := (hv l w₀).values
    refine ⟨2 * δ, δ ^ 2, ω, θ, mul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by simp [hδ])),
      hω, fun s => ?_⟩
    rw [eval_U, eval_D]
    exact hval s
  · intro l s
    obtain ⟨hu, hb⟩ := (hv l w₀).bounds s
    exact le_radius _ _ _ _ hu (hb.trans (le_add_of_nonneg_left (abs_nonneg _)))
  · intro g
    simpa only [mul_assoc] using (hg g).2.2

end Langlands.KazhdanPatterson.RankTwoMoments
