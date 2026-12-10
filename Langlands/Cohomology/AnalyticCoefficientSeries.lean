import Langlands.Cohomology.AnalyticSectionCoordinates
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Summing analytic coefficients on an increasing sequence of opens -/

noncomputable section

open CategoryTheory Metric Opposite Set TopologicalSpace
open Langlands.Analysis.SeveralComplex

namespace Langlands.Cohomology

variable {X : TopCat.{0}} {d : ℕ} {e : X → Fin d → ℂ}
  {O : X.Sheaf CommRingCat.{0}} (C : AnalyticSectionCoordinates O e)

private theorem analyticOnNhd_tsum_of_uniform_bound
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (f : ℕ → (Fin d → ℂ) → ℂ)
    {a : ℕ → ℝ} (ha : Summable a) (hf : ∀ k, AnalyticOnNhd ℂ (f k) U)
    (hb : ∀ z ∈ U, ∀ k, ‖f k z‖ ≤ a k) :
    AnalyticOnNhd ℂ (fun z => ∑' k, f k z) U := by
  apply analyticOnNhd_of_differentiableOn hU
  intro z hz
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU z hz
  let r := ρ / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hsmall : ball z r ⊆ U := (ball_subset_ball (by dsimp [r]; linarith)).trans hρU
  have hclosed (y : Fin d → ℂ) (hy : y ∈ ball z r) : closedBall y r ⊆ U := by
    intro x hx
    apply hρU
    rw [mem_ball] at hy ⊢
    rw [mem_closedBall] at hx
    linarith [dist_triangle x y z, show r = ρ / 3 from rfl]
  have hdiff (k : ℕ) : DifferentiableOn ℂ (f k) U :=
    fun y hy => (hf k y hy).differentiableAt.differentiableWithinAt
  have hnorm (k : ℕ) (y : Fin d → ℂ) (hy : y ∈ ball z r) :
      ‖fderiv ℂ (f k) y‖ ≤ a k / r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg ((norm_nonneg _).trans (hb z hz k)) hr.le)
    intro v
    calc
      _ ≤ a k * ‖v‖ / r :=
        norm_fderiv_apply_le_of_closedBall hU (hdiff k) hr (hclosed y hy)
          (fun x hx => hb x (hclosed y hy hx) k) v
      _ = a k / r * ‖v‖ := mul_div_right_comm _ _ _
  have hs : HasFDerivAt (fun y => ∑' k, f k y) (∑' k, fderiv ℂ (f k) z) z :=
    hasFDerivAt_tsum_of_isPreconnected (ha.div_const r) isOpen_ball (convex_ball z r).isPreconnected
      (fun k y hy => (hf k y (hsmall hy)).differentiableAt.hasFDerivAt)
      hnorm (mem_ball_self hr) (Summable.of_norm_bounded ha (fun k => hb z hz k))
      (mem_ball_self hr)
  exact hs.differentiableAt.differentiableWithinAt

private theorem exists_section_tsum {U : Opens X} (t : ℕ → O.obj.obj (op U))
    {a : ℕ → ℝ} (ha : Summable a) (hb : ∀ x : U, ∀ k, ‖C.eval U (t k) x‖ ≤ a k) :
    ∃ s : O.obj.obj (op U), ∀ x : U, C.eval U s x = ∑' k, C.eval U (t k) x := by
  choose f hf he using fun k => C.exists_analytic (t k)
  have han := analyticOnNhd_tsum_of_uniform_bound (C.isOpenEmbedding.isOpenMap _ U.isOpen) f ha hf
    (by rintro _ ⟨x, hx, rfl⟩ k; rw [he k ⟨x, hx⟩]; exact hb ⟨x, hx⟩ k)
  obtain ⟨s, hs⟩ := C.exists_section han
  exact ⟨s, fun x => (hs x).trans (tsum_congr fun k => he k x)⟩

section MatrixSeries

variable {A : ℕ → Opens X} (hA : Monotone A) {m : ℕ → Type} [∀ n, Fintype (m n)]
  (T : ∀ n, Matrix (m n) (m (n + 1)) (O.obj.obj (op (A n))))
  (v : ∀ n, Matrix (m (n + 1)) Unit (O.obj.obj (op (A n))))

private def correctionTerms : ℕ → ∀ n, Matrix (m n) Unit (O.obj.obj (op (A n)))
  | 0, n => T n * v n
  | k + 1, n => T n * (correctionTerms k (n + 1)).map (O.obj.map (homOfLE (hA (Nat.le_succ n))).op)

set_option maxHeartbeats 600000 in
/-- Successive matrix transfers of geometrically bounded errors sum to analytic
coefficients satisfying the inhomogeneous transfer equation. -/
theorem exists_coefficients_eq_transfer (B w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hBw : ∀ n, B n * w (n + 1) = w n)
    (hT : ∀ n (x : A n) (i : m n), ∑ j, ‖C.atPoint x (T n i j)‖ ≤ B n)
    (hv : ∀ n (x : A n) (i : m (n + 1)) (j : Unit),
      ‖C.atPoint x (v n i j)‖ ≤ (1 / 2 : ℝ) ^ n * w (n + 1)) :
    ∃ c : ∀ n, Matrix (m n) Unit (O.obj.obj (op (A n))),
      ∀ n, c n = T n * (v n + (c (n + 1)).map (O.obj.map (homOfLE (hA (Nat.le_succ n))).op)) := by
  let r := correctionTerms hA T v
  have hmul (n : ℕ) (x : A n) (i : m n) (j : Unit)
      (D : Matrix (m (n + 1)) Unit (O.obj.obj (op (A n))))
      {b : ℝ} (hb : 0 ≤ b) (hD : ∀ l, ‖C.atPoint x (D l j)‖ ≤ b) :
      ‖C.atPoint x ((T n * D) i j)‖ ≤ B n * b := by
    simp only [Matrix.mul_apply, map_sum, map_mul]
    calc
      _ ≤ ∑ l, ‖C.atPoint x (T n i l) * C.atPoint x (D l j)‖ := norm_sum_le _ _
      _ ≤ ∑ l, ‖C.atPoint x (T n i l)‖ * b :=
        Finset.sum_le_sum fun l _ => by rw [norm_mul]; gcongr; exact hD l
      _ = (∑ l, ‖C.atPoint x (T n i l)‖) * b := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hT n x i) hb
  have hres (n : ℕ) (x : A n) (s : O.obj.obj (op (A (n + 1)))) :
      C.atPoint x (O.obj.map (homOfLE (hA (Nat.le_succ n))).op s) =
        C.atPoint (⟨x, hA (Nat.le_succ n) x.2⟩ : A (n + 1)) s :=
    C.eval_res (hA (Nat.le_succ n)) s x
  have hbound (k n : ℕ) (x : A n) (i : m n) (j : Unit) :
      ‖C.atPoint x (r k n i j)‖ ≤ (1 / 2 : ℝ) ^ (n + k) * w n := by
    induction k generalizing n with
    | zero =>
      change ‖C.atPoint x ((T n * v n) i j)‖ ≤ _
      calc
        _ ≤ B n * ((1 / 2 : ℝ) ^ n * w (n + 1)) :=
          hmul n x i j _ (mul_nonneg (by positivity) (hw _)) fun l => hv n x l j
        _ = _ := by rw [mul_left_comm, hBw, Nat.add_zero]
    | succ k ih =>
      change ‖C.atPoint x ((T n * (r k (n + 1)).map
        (O.obj.map (homOfLE (hA (Nat.le_succ n))).op)) i j)‖ ≤ _
      calc
        _ ≤ B n * ((1 / 2 : ℝ) ^ (n + 1 + k) * w (n + 1)) :=
          hmul n x i j _ (mul_nonneg (by positivity) (hw _)) fun l => by
            rw [Matrix.map_apply, hres]
            exact ih (n + 1) _ l
        _ = _ := by rw [mul_left_comm, hBw, show n + 1 + k = n + (k + 1) by omega]
  have hgeom (n : ℕ) : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (n + k) * w n) := by
    simp only [pow_add, mul_assoc]
    exact ((summable_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_right
      (w n)).mul_left _
  have hsum (n : ℕ) (x : A n) (i : m n) (j : Unit) :
      Summable (fun k => C.atPoint x (r k n i j)) :=
    Summable.of_norm_bounded (hgeom n) fun k => hbound k n x i j
  choose c hc using fun (n : ℕ) (i : m n) (j : Unit) =>
    exists_section_tsum C (fun k => r k n i j) (hgeom n) (fun x k => hbound k n x i j)
  have hc' (n : ℕ) (i : m n) (j : Unit) (x : A n) :
      C.atPoint x (c n i j) = ∑' k, C.atPoint x (r k n i j) := hc n i j x
  refine ⟨fun n => c n, fun n => C.matrix_ext fun x => ?_⟩
  ext i j
  let y : A (n + 1) := ⟨x, hA (Nat.le_succ n) x.2⟩
  change C.atPoint x (c n i j) =
    C.atPoint x ((T n * (v n + Matrix.map (c (n + 1))
      (O.obj.map (homOfLE (hA (Nat.le_succ n))).op))) i j)
  rw [hc', (hsum n x i j).tsum_eq_zero_add, Matrix.mul_add]
  have hterm (k : ℕ) : C.atPoint x (r (k + 1) n i j) =
      ∑ l, C.atPoint x (T n i l) * C.atPoint y (r k (n + 1) l j) := by
    change C.atPoint x ((T n * (r k (n + 1)).map
      (O.obj.map (homOfLE (hA (Nat.le_succ n))).op)) i j) = _
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, hres, y]
  have hs : ∀ l ∈ (Finset.univ : Finset (m (n + 1))), Summable (fun k : ℕ =>
      C.atPoint x (T n i l) * C.atPoint y (r k (n + 1) l j)) :=
    fun l _ => (hsum (n + 1) y l j).mul_left _
  change C.atPoint x ((T n * v n) i j) + _ = _
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum hs]
  simp only [Matrix.add_apply, Matrix.mul_apply, map_add, map_sum, map_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => ?_)
  change _ = C.atPoint x (T n i l) *
    C.atPoint x (O.obj.map (homOfLE (hA (Nat.le_succ n))).op (c (n + 1) l j))
  rw [hres, tsum_mul_left, hc']

end MatrixSeries

end Langlands.Cohomology
