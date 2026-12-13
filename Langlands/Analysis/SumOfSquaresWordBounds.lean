import Langlands.Analysis.SumOfSquaresResolvent
import Langlands.Analysis.SumOfSquaresWordCommutator
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Bounds on words in skew-symmetric operators

If the directions span their commutators, powers of one minus the sum of
squares bound all words of any fixed length on the common domain.
-/

noncomputable section

open scoped InnerProductSpace NNReal

set_option autoImplicit false

namespace Langlands.Analysis.SumOfSquares

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] {D : Submodule ℂ H} (X : ι → Module.End ℂ D)

/-- The maximal norm of a word of length `m` applied to `x`. -/
def wordNorm (m : ℕ) (x : D) : ℝ :=
  ↑(Finset.univ.sup fun w : Fin m → ι => ‖(wordProduct X (List.ofFn w) x : H)‖₊)

theorem wordNorm_nonneg (m : ℕ) (x : D) : 0 ≤ wordNorm X m x :=
  NNReal.coe_nonneg _

theorem norm_wordProduct_le_wordNorm {m : ℕ} (w : Fin m → ι) (x : D) :
    ‖(wordProduct X (List.ofFn w) x : H)‖ ≤ wordNorm X m x := by
  classical
  exact_mod_cast Finset.le_sup (f := fun w : Fin m → ι =>
    ‖(wordProduct X (List.ofFn w) x : H)‖₊) (Finset.mem_univ w)

theorem wordNorm_le {m : ℕ} {x : D} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ w : Fin m → ι, ‖(wordProduct X (List.ofFn w) x : H)‖ ≤ a) :
    wordNorm X m x ≤ a := by
  classical
  have hs : (Finset.univ.sup fun w : Fin m → ι => ‖(wordProduct X (List.ofFn w) x : H)‖₊) ≤
      (⟨a, ha⟩ : ℝ≥0) :=
    Finset.sup_le fun w _ => NNReal.coe_le_coe.mp (h w)
  exact NNReal.coe_le_coe.mpr hs

@[simp] theorem wordNorm_zero (x : D) : wordNorm X 0 x = ‖(x : H)‖ := by
  apply le_antisymm
  · apply wordNorm_le X (norm_nonneg _)
    intro w
    rw [List.ofFn_zero, wordProduct_nil, Module.End.one_apply]
  · simpa only [List.ofFn_zero, wordProduct_nil, Module.End.one_apply] using
      norm_wordProduct_le_wordNorm X (Fin.elim0 : Fin 0 → ι) x

theorem norm_apply_le_mul_wordNorm {m : ℕ} {T : Module.End ℂ D}
    (hT : T ∈ wordProductSpan X m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, ‖(T x : H)‖ ≤ C * wordNorm X m x := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨w, rfl⟩ := hT
    exact ⟨1, zero_le_one, fun x => by
      rw [one_mul]
      exact norm_wordProduct_le_wordNorm X w x⟩
  | zero =>
    exact ⟨0, le_rfl, fun x => by simp⟩
  | add T U _ _ hT hU =>
    obtain ⟨C, hC, hT⟩ := hT
    obtain ⟨E, hE, hU⟩ := hU
    refine ⟨C + E, add_nonneg hC hE, fun x => ?_⟩
    rw [LinearMap.add_apply, Submodule.coe_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hT x) (hU x))
  | smul z T _ hT =>
    obtain ⟨C, hC, hT⟩ := hT
    refine ⟨‖z‖ * C, mul_nonneg (norm_nonneg _) hC, fun x => ?_⟩
    rw [LinearMap.smul_apply, Submodule.coe_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT x) (norm_nonneg _)

local notation "P" X => (1 - ∑ i, X i * X i)

private theorem commutator_bound
    (hX : ∀ i j, X i * X j - X j * X i ∈ wordProductSpan X 1) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Fin m → ι) (x : D),
      ‖(((P X) * wordProduct X (List.ofFn w) - wordProduct X (List.ofFn w) * (P X)) x : H)‖ ≤
        C * wordNorm X (m + 1) x := by
  classical
  have h (w : Fin m → ι) := one_sub_sumOfSquares_word_commutator_mem X hX (List.ofFn w)
  simp only [List.length_ofFn] at h
  choose C hC hbound using fun w => norm_apply_le_mul_wordNorm X (h w)
  refine ⟨∑ w, C w, Finset.sum_nonneg fun w _ => hC w, fun w x => (hbound w x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun v _ => hC v) (Finset.mem_univ w)) (wordNorm_nonneg X _ _)

private theorem energy
    (hX : ∀ i (x y : D), ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ)
    (x : D) :
    RCLike.re ⟪((P X) x : H), (x : H)⟫_ℂ =
      ‖(x : H)‖ ^ 2 + ∑ i, ‖(X i x : H)‖ ^ 2 := by
  have h (i : ι) : RCLike.re ⟪(X i (X i x) : H), (x : H)⟫_ℂ = -‖(X i x : H)‖ ^ 2 := by
    rw [hX i (X i x) x, map_neg, inner_self_eq_norm_sq]
  simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Submodule.coe_sub, Submodule.coe_sum, inner_sub_left, sum_inner, map_sub, map_sum,
    inner_self_eq_norm_sq, h, Finset.sum_neg_distrib, sub_neg_eq_add]

private theorem wordNorm_succ_le
    (hskew : ∀ i (x y : D), ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ)
    (hX : ∀ i j, X i * X j - X j * X i ∈ wordProductSpan X 1) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D,
      wordNorm X (m + 1) x ≤ wordNorm X m ((P X) x) + (1 + C) * wordNorm X m x := by
  classical
  obtain ⟨C, hC, hcomm⟩ := commutator_bound X hX m
  refine ⟨C, hC, fun x => ?_⟩
  let a := wordNorm X m x
  let b := wordNorm X m ((P X) x)
  let u := wordNorm X (m + 1) x
  have ha : 0 ≤ a := wordNorm_nonneg X _ _
  have hb : 0 ≤ b := wordNorm_nonneg X _ _
  have hu : 0 ≤ u := wordNorm_nonneg X _ _
  have hr : 0 ≤ a * (b + C * u) := mul_nonneg ha (add_nonneg hb (mul_nonneg hC hu))
  have hword (w : Fin (m + 1) → ι) :
      ‖(wordProduct X (List.ofFn w) x : H)‖ ^ 2 ≤ a * (b + C * u) := by
    let tail : Fin m → ι := fun i => w i.succ
    let W := wordProduct X (List.ofFn tail)
    let y := W x
    have hy : ‖(y : H)‖ ≤ a := norm_wordProduct_le_wordNorm X tail x
    have hWy : ‖(W ((P X) x) : H)‖ ≤ b := norm_wordProduct_le_wordNorm X tail ((P X) x)
    have hsub : ‖(((P X) y - W ((P X) x) : D) : H)‖ ≤ C * u := hcomm tail x
    have hPy : ‖((P X) y : H)‖ ≤ b + C * u := by
      rw [Submodule.coe_sub] at hsub
      have h := (norm_add_le ((P X) y - W ((P X) x) : H) (W ((P X) x) : H)).trans
        (add_le_add hsub hWy)
      rwa [sub_add_cancel, add_comm (C * u)] at h
    rw [List.ofFn_succ, wordProduct_cons, Module.End.mul_apply]
    change ‖(X (w 0) y : H)‖ ^ 2 ≤ a * (b + C * u)
    calc
      ‖(X (w 0) y : H)‖ ^ 2 ≤ ∑ i, ‖(X i y : H)‖ ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg ‖(X i y : H)‖) (Finset.mem_univ (w 0))
      _ ≤ RCLike.re ⟪((P X) y : H), (y : H)⟫_ℂ := by
        rw [energy X hskew]
        exact le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ ‖((P X) y : H)‖ * ‖(y : H)‖ :=
        (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ a * (b + C * u) := by
        rw [mul_comm a]
        exact mul_le_mul hPy hy (norm_nonneg _) (add_nonneg hb (mul_nonneg hC hu))
  have hsqrt : u ≤ Real.sqrt (a * (b + C * u)) :=
    wordNorm_le X (Real.sqrt_nonneg _) fun w => Real.le_sqrt_of_sq_le (hword w)
  have hs := (Real.le_sqrt hu hr).mp hsqrt
  have h₁ : u ^ 2 ≤ 2 * a * b + (C * a) ^ 2 := by
    nlinarith only [hs, sq_nonneg (u - C * a)]
  have h₂ : u ^ 2 ≤ b ^ 2 + a ^ 2 + (C * a) ^ 2 := by
    nlinarith only [h₁, sq_nonneg (b - a)]
  have h₃ : b + a + C * a ≥ 0 := add_nonneg (add_nonneg hb ha) (mul_nonneg hC ha)
  have h₄ : u ^ 2 ≤ (b + a + C * a) ^ 2 := by
    nlinarith only [h₂, mul_nonneg hb ha, mul_nonneg (add_nonneg hb ha) (mul_nonneg hC ha)]
  simpa only [add_mul, one_mul, ← add_assoc] using le_of_sq_le_sq h₄ h₃

/-- A fixed power of one minus the sum of squares bounds every word of the
same length when the skew-symmetric directions span their commutators. -/
theorem wordNorm_le_norm_pow [CompleteSpace H]
    (hskew : ∀ i (x y : D), ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ)
    (hX : ∀ i j, X i * X j - X j * X i ∈ wordProductSpan X 1) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, wordNorm X m x ≤ C * ‖(((P X) ^ m) x : H)‖ := by
  have hlower (x : D) : ‖(x : H)‖ ≤ ‖((P X) x : H)‖ := by
    have h : resolvent X ((P X) x : H) = (x : H) := by
      simpa only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply,
        Module.End.mul_apply] using resolvent_apply_sub_sum hskew x
    rw [← h]
    exact ((resolvent X).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_resolvent_le X))
  induction m with
  | zero =>
    exact ⟨1, zero_le_one, fun x => by simp [Module.End.one_apply]⟩
  | succ m ih =>
    obtain ⟨K, hK, hbound⟩ := ih
    obtain ⟨C, hC, hstep⟩ := wordNorm_succ_le X hskew hX m
    have hcoef : 0 ≤ 1 + C := add_nonneg zero_le_one hC
    refine ⟨K + (1 + C) * K, add_nonneg hK (mul_nonneg hcoef hK), fun x => ?_⟩
    have h₁ : wordNorm X m ((P X) x) ≤ K * ‖(((P X) ^ (m + 1)) x : H)‖ := by
      rw [pow_succ, Module.End.mul_apply]
      exact hbound _
    have h₂ : wordNorm X m x ≤ K * ‖(((P X) ^ (m + 1)) x : H)‖ := by
      rw [pow_succ', Module.End.mul_apply]
      exact (hbound x).trans (mul_le_mul_of_nonneg_left (hlower _) hK)
    rw [add_mul, mul_assoc]
    exact (hstep x).trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hcoef))

end Langlands.Analysis.SumOfSquares
