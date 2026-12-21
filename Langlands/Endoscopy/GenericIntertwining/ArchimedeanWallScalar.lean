import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGrades
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! # Arthur's same-Levi scalar on archimedean Weil blocks -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean Filter
open scoped ComplexConjugate _root_.Topology

/-- The scalar multiplying the integral at argument `w` of one grade.
The ratio of epsilons is taken for the same twist in numerator and denominator. -/
def arthur (g : GradedFactor) (w : ℂ) : ℂ :=
  ((g.eps.val w : ℂ) / g.eps.val (1 / 2 + w)) *
    (g.L.L.denominator w / g.L.L.denominator (1 + w))

theorem arthur_meromorphic (g : GradedFactor) (a : ℂ) : MeromorphicAt (arthur g) a := by
  have he := g.eps.entire
  have hL := g.L.L.entire
  exact ((he.analyticAt a).meromorphicAt.div
    ((he.comp ((differentiable_const (1 / 2 : ℂ)).add differentiable_id)).analyticAt a).meromorphicAt).mul
    ((hL.analyticAt a).meromorphicAt.div
      ((hL.comp ((differentiable_const (1 : ℂ)).add differentiable_id)).analyticAt a).meromorphicAt)

theorem arthur_eventually_ne (g : GradedFactor) (a : ℂ) :
    ∀ᶠ w in 𝓝[≠] a, arthur g w ≠ 0 := by
  have ht : Tendsto (fun w : ℂ => 1 + w) (𝓝[≠] a) (𝓝[≠] (1 + a)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(((continuous_const (y := (1 : ℂ))).add continuous_id).tendsto a).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ h => mt add_left_cancel h⟩
  filter_upwards [g.L.L.denominator_eventually_ne_zero a,
    ht.eventually (g.L.L.denominator_eventually_ne_zero (1 + a))] with w h h'
  exact mul_ne_zero (div_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (div_ne_zero h h')

section Scale

/-- Contribution of a one-dimensional real summand with character scale `r > 0`. -/
def halfScale (r : ℝ) : ℂ := (r : ℂ) ^ (-(1 / 2 : ℂ))

theorem halfScale_conj {r : ℝ} (hr : 0 < r) : conj (halfScale r) = halfScale r := by
  have he : halfScale r = ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hr.le]
    simp [halfScale]
  rw [he, Complex.conj_ofReal]

theorem halfScale_sq {r : ℝ} (hr : 0 < r) : halfScale r ^ 2 = (r : ℂ)⁻¹ := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [halfScale, pow_two, ← Complex.cpow_add _ _ hr', show -(1 / 2 : ℂ) + -(1 / 2) = -1 by ring,
    Complex.cpow_neg_one]

private theorem scale_step {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (r : ℂ) ^ (w - 1) = halfScale r * (r : ℂ) ^ (1 / 2 + w - 1) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [halfScale, ← Complex.cpow_add _ _ hr']
  congr 1
  ring

private theorem scale_step_two {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (r : ℂ) ^ (2 * (w - 1)) = (r : ℂ)⁻¹ * (r : ℂ) ^ (2 * (1 / 2 + w - 1)) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hr']
  congr 1
  ring

theorem real_epsilon_scale (xs : List RealBlock) (a : ℝˣ) (c : NNReal) (hc : 0 < c) (w : ℂ) :
    (realEpsilon xs a c hc w : ℂ) / realEpsilon xs a c hc (1 / 2 + w) =
      halfScale |(a : ℝ)| ^ realRank xs := by
  rw [div_eq_iff (Units.ne_zero _)]
  induction xs with
  | nil => simp
  | cons d xs ih =>
    have hd : (d.epsilon a c hc w : ℂ) =
        halfScale |(a : ℝ)| ^ d.rank * (d.epsilon a c hc (1 / 2 + w) : ℂ) := by
      have ha := abs_pos.mpr a.ne_zero
      cases d with
      | character χ =>
        simp only [RealBlock.epsilon, RealCharacterData.coe_epsilon, RealBlock.rank, pow_one]
        rw [scale_step ha w]
        ring
      | induced χ =>
        simp only [RealBlock.epsilon, ComplexCharacterData.coe_realInducedEpsilon, RealBlock.rank]
        rw [halfScale_sq ha, scale_step_two ha w]
        ring
    rw [realEpsilon_cons, realEpsilon_cons, Units.val_mul, Units.val_mul, hd, ih,
      realRank_cons, pow_add]
    ring

theorem complex_epsilon_scale (ds : List ComplexCharacterData) (a : ℂˣ)
    (c : NNReal) (hc : 0 < c) (w : ℂ) :
    (complexEpsilon ds a c hc w : ℂ) / complexEpsilon ds a c hc (1 / 2 + w) =
      (‖(a : ℂ)‖ : ℂ)⁻¹ ^ ds.length := by
  rw [div_eq_iff (Units.ne_zero _)]
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [complexEpsilon_cons, complexEpsilon_cons, Units.val_mul, Units.val_mul, ih,
      List.length_cons, pow_succ, ComplexCharacterData.coe_epsilon,
      ComplexCharacterData.coe_epsilon, scale_step_two (norm_pos_iff.mpr a.ne_zero) w]
    ring

end Scale

section Conjugate

private theorem imaginary_conj {u : ℂ} (hu : u.re = 0) : conj u = -u := by
  apply Complex.ext <;> simp [hu]

private theorem real_char_conj (d : RealCharacterData) (h : d.exponent.re = 0) (w : ℂ) :
    d.inverse.lFactor.denominator (conj w) = conj (d.lFactor.denominator w) := by
  change (Complex.Gammaℝ (conj w + (-d.exponent + (d.parity.val : ℂ))))⁻¹ =
    conj (Complex.Gammaℝ (w + (d.exponent + (d.parity.val : ℂ))))⁻¹
  rw [map_inv₀, ← Complex.Gammaℝ_conj, map_add, map_add, imaginary_conj h, map_natCast]

private theorem complex_char_conj (d : ComplexCharacterData) (h : d.exponent.re = 0) (w : ℂ) :
    d.inverse.lFactor.denominator (conj w) = conj (d.lFactor.denominator w) := by
  change (Complex.Gammaℂ (conj w + (-d.exponent + ((-d.weight).natAbs : ℂ) / 2)))⁻¹ =
    conj (Complex.Gammaℂ (w + (d.exponent + (d.weight.natAbs : ℂ) / 2)))⁻¹
  rw [map_inv₀, ← Complex.Gammaℂ_conj, map_add, map_add, imaginary_conj h, map_div₀,
    map_natCast, map_ofNat, Int.natAbs_neg]

theorem RealBlocks.denominator_conj (X : RealBlocks) (w : ℂ) :
    X.dual.factor.L.denominator (conj w) = conj (X.factor.L.denominator w) := by
  rcases X with ⟨xs, hx⟩
  change (realLFactor (xs.map dualRealBlock)).denominator (conj w) =
    conj ((realLFactor xs).denominator w)
  induction xs with
  | nil => exact (map_one _).symm
  | cons d ds ih =>
    have hd : (dualRealBlock d).lFactor.denominator (conj w) = conj (d.lFactor.denominator w) := by
      have h := hx d List.mem_cons_self
      cases d with
      | character χ => exact real_char_conj χ h w
      | induced χ => exact complex_char_conj χ h w
    rw [List.map_cons, realLFactor_cons, realLFactor_cons, ReciprocalEntire.denominator_mul,
      ReciprocalEntire.denominator_mul, hd, ih (fun e he => hx e (List.mem_cons_of_mem _ he)),
      map_mul]

theorem ComplexBlocks.denominator_conj (X : ComplexBlocks) (w : ℂ) :
    X.dual.factor.L.denominator (conj w) = conj (X.factor.L.denominator w) := by
  rcases X with ⟨ds, hx⟩
  change (complexLFactor (ds.map ComplexCharacterData.inverse)).denominator (conj w) =
    conj ((complexLFactor ds).denominator w)
  induction ds with
  | nil => exact (map_one _).symm
  | cons d ds ih =>
    rw [List.map_cons, complexLFactor_cons, complexLFactor_cons, ReciprocalEntire.denominator_mul,
      ReciprocalEntire.denominator_mul, complex_char_conj d (hx d List.mem_cons_self),
      ih (fun e he => hx e (List.mem_cons_of_mem _ he)), map_mul]

theorem RealBlocks.arthur_eq (X : RealBlocks) (a : ℝˣ) (c : NNReal) (hc : 0 < c) (w : ℂ) :
    arthur (X.grade a c hc) w = halfScale |(a : ℝ)| ^ realRank X.blocks *
      (X.factor.L.denominator w / X.factor.L.denominator (1 + w)) :=
  congrArg (· * (X.factor.L.denominator w / X.factor.L.denominator (1 + w)))
    (real_epsilon_scale X.blocks a c hc w)

theorem ComplexBlocks.arthur_eq (X : ComplexBlocks) (a : ℂˣ) (c : NNReal) (hc : 0 < c) (w : ℂ) :
    arthur (X.grade a c hc) w = (‖(a : ℂ)‖ : ℂ)⁻¹ ^ X.blocks.length *
      (X.factor.L.denominator w / X.factor.L.denominator (1 + w)) :=
  congrArg (· * (X.factor.L.denominator w / X.factor.L.denominator (1 + w)))
    (complex_epsilon_scale X.blocks a c hc w)

theorem realRank_dual (xs : List RealBlock) :
    realRank (xs.map dualRealBlock) = realRank xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, realRank_cons, realRank_cons, ih]
    cases d <;> rfl

theorem RealBlocks.arthur_conj (X : RealBlocks) (a : ℝˣ) (c : NNReal) (hc : 0 < c) (w : ℂ) :
    arthur (X.dual.grade a c hc) (conj w) = conj (arthur (X.grade a c hc) w) := by
  have hr : realRank X.dual.blocks = realRank X.blocks := realRank_dual _
  rw [arthur_eq, arthur_eq, hr, map_mul, map_pow, halfScale_conj (abs_pos.mpr a.ne_zero),
    map_div₀, X.denominator_conj, ← X.denominator_conj (1 + w), map_add, map_one]

theorem ComplexBlocks.arthur_conj (X : ComplexBlocks) (a : ℂˣ) (c : NNReal) (hc : 0 < c) (w : ℂ) :
    arthur (X.dual.grade a c hc) (conj w) = conj (arthur (X.grade a c hc) w) := by
  have hr : X.dual.blocks.length = X.blocks.length := List.length_map ComplexCharacterData.inverse
  rw [arthur_eq, arthur_eq, hr, map_mul, map_pow, map_inv₀, Complex.conj_ofReal,
    map_div₀, X.denominator_conj, ← X.denominator_conj (1 + w), map_add, map_one]

end Conjugate

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
