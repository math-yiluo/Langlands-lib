import Langlands.Shimura.Unitary.SignatureSimilitudeFrame
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Diagonal deformations in normalized similitude frames -/

noncomputable section

open Matrix Polynomial Filter Topology

set_option autoImplicit false

namespace Langlands.Shimura

section Commutant

variable {n : ℕ}

/-- A matrix commutes with a diagonal matrix exactly when it has no entry joining two
different diagonal values. -/
theorem mul_diagonal_eq_diagonal_mul_iff {X : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} :
    X * diagonal d = diagonal d * X ↔ ∀ i j, d i ≠ d j → X i j = 0 := by
  constructor
  · intro h i j hij
    have h1 := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at h1
    have h2 : (d j - d i) * X i j = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (sub_eq_zero.mp h3).symm hij
    · exact h3
  · intro h
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : d i = d j
    · rw [hij, mul_comm]
    · rw [h i j hij, zero_mul, mul_zero]

theorem conj_units_inj (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {X Y : Matrix (Fin n) (Fin n) ℂ} :
    ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * X * U =
        ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * Y * U ↔ X = Y := by
  constructor
  · intro h
    have h1 := congrArg (fun Z => (U : Matrix (Fin n) (Fin n) ℂ) * Z *
      ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) h
    simpa [mul_assoc] using h1
  · rintro rfl
    rfl

/-- Commuting with `U diag(d) U⁻¹` is commuting with `diag(d)` in the frame `U`. -/
theorem commute_conj_diagonal_iff (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    X * (U * diagonal d * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) =
        U * diagonal d * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * X ↔
      ∀ i j, d i ≠ d j →
        (((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * X * U) i j = 0 := by
  rw [← mul_diagonal_eq_diagonal_mul_iff, ← conj_units_inj U]
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]

/-- A matrix commuting with `U diag(d) U⁻¹` commutes with `U diag(w) U⁻¹` whenever `w` is
constant on the level sets of `d`. -/
theorem commute_conj_diagonal_of_commute (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {X : Matrix (Fin n) (Fin n) ℂ} {d w : Fin n → ℂ} (hdw : ∀ i j, d i = d j → w i = w j)
    (hX : X * (U * diagonal d * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ)) =
      U * diagonal d * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * X) :
    X * (U * diagonal w * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ)) =
      U * diagonal w * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * X := by
  rw [commute_conj_diagonal_iff] at hX ⊢
  exact fun i j hij => hX i j fun h => hij (hdw i j h)

end Commutant

section Spectrum

variable {n : ℕ}

/-- The characteristic polynomial of a matrix with eigenframe `U` and eigenvalue list `d`. -/
theorem charpoly_eq_prod_of_frame {A : Matrix (Fin n) (Fin n) ℂ}
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU : A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d) :
    A.charpoly = ∏ i, (X - C (d i)) := by
  have hdet : IsUnit (U : Matrix (Fin n) (Fin n) ℂ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
  have h := C_det_mul_charpoly_of_mul_eq_mul hU
  have hC : (C (U : Matrix (Fin n) (Fin n) ℂ).det : ℂ[X]) ≠ 0 := C_ne_zero.mpr hdet.ne_zero
  rwa [mul_right_inj' hC, charpoly_diagonal] at h

theorem charpoly_roots_of_frame {A : Matrix (Fin n) (Fin n) ℂ}
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU : A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d) :
    A.charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_eq_prod_of_frame U hU, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map d),
    Multiset.map_map]
  rfl

theorem mem_charpoly_roots_of_frame {A : Matrix (Fin n) (Fin n) ℂ}
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU : A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d) (i : Fin n) :
    d i ∈ A.charpoly.roots := by
  rw [charpoly_roots_of_frame U hU]
  exact Multiset.mem_map_of_mem d (Finset.mem_univ i)

theorem charpoly_roots_nodup_of_frame {A : Matrix (Fin n) (Fin n) ℂ}
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU : A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d) (hd : Function.Injective d) :
    A.charpoly.roots.Nodup := by
  rw [charpoly_roots_of_frame U hU]
  exact Multiset.Nodup.map hd Finset.univ.nodup

end Spectrum

section Rotation

variable {n : ℕ}

/-- The rotation angles of a normalized frame: `i + 1` at a self-paired index `i`, and `0`
at the two others. -/
def frameAngle (c : ℝ) (d : Fin n → ℂ) (i : Fin n) : ℝ :=
  if Complex.normSq (d i) = c then (i : ℝ) + 1 else 0

/-- The rotation factors `exp(i s θ_k)` with the angles `frameAngle`. -/
def frameRotation (c : ℝ) (d : Fin n → ℂ) (s : ℝ) (i : Fin n) : ℂ :=
  Complex.exp (((s * frameAngle c d i : ℝ) : ℂ) * Complex.I)

theorem frameRotation_zero (c : ℝ) (d : Fin n → ℂ) (i : Fin n) :
    frameRotation c d 0 i = 1 := by
  simp [frameRotation]

theorem frameRotation_of_not_selfPaired {c : ℝ} {d : Fin n → ℂ} (s : ℝ) {i : Fin n}
    (hi : Complex.normSq (d i) ≠ c) : frameRotation c d s i = 1 := by
  simp [frameRotation, frameAngle, hi]

theorem normSq_frameRotation (c : ℝ) (d : Fin n → ℂ) (s : ℝ) (i : Fin n) :
    Complex.normSq (frameRotation c d s i) = 1 := by
  rw [Complex.normSq_eq_norm_sq, frameRotation, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem continuous_frameRotation (c : ℝ) (d : Fin n → ℂ) (i : Fin n) :
    Continuous fun s : ℝ => frameRotation c d s i := by
  unfold frameRotation
  fun_prop

/-- The rotation preserves the normal form of the Gram matrix. -/
theorem similitudeFrameGram_rotation (c : ℝ) (d : Fin n → ℂ) (s : ℝ) (i j : Fin n)
    (h : similitudeFrameGram c d i j ≠ 0) :
    star (frameRotation c d s i) * frameRotation c d s j = 1 := by
  simp only [similitudeFrameGram, Matrix.of_apply] at h
  by_cases hi : Complex.normSq (d i) = c
  · rw [ite_eq_left hi] at h
    have hij : i = j := by
      by_contra hij
      exact h (ite_eq_right hij)
    subst hij
    exact (star_mul_self_eq_iff _ 1).mpr (by rw [normSq_frameRotation])
  · rw [ite_eq_right hi] at h
    have hj : Complex.normSq (d j) ≠ c := fun hj => h (ite_eq_left (Or.inl hj))
    rw [frameRotation_of_not_selfPaired s hi, frameRotation_of_not_selfPaired s hj, star_one,
      one_mul]

private theorem frameAngle_mem (c : ℝ) (d : Fin n → ℂ) {i : Fin n}
    (hi : Complex.normSq (d i) = c) : frameAngle c d i = (i : ℝ) + 1 := by
  simp [frameAngle, hi]

/-- For small positive `s`, the rotated eigenvalues `d k * exp(i s θ_k)` are pairwise distinct,
provided equal eigenvalues only occur at self-paired indices and `c ≠ 0`. -/
theorem eventually_injective_rotation {c : ℝ} (hc : c ≠ 0) {d : Fin n → ℂ}
    (hd : ∀ i j, i ≠ j → d i = d j → Complex.normSq (d i) = c) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Function.Injective fun i => d i * frameRotation c d s i := by
  have key : ∀ i j : Fin n, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      i ≠ j → d i * frameRotation c d s i ≠ d j * frameRotation c d s j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    by_cases hdij : d i = d j
    · have hi : Complex.normSq (d i) = c := hd i j hij hdij
      have hj : Complex.normSq (d j) = c := hd j i (Ne.symm hij) hdij.symm
      have hd0 : d i ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hi
        exact hc hi.symm
      have hpos : (0 : ℝ) < Real.pi / ((n : ℝ) + 1) := by positivity
      filter_upwards [Ioo_mem_nhdsGT hpos] with s hs _ heq
      rw [hdij] at heq hd0
      have hrot := mul_left_cancel₀ hd0 heq
      unfold frameRotation at hrot
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hrot
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, mul_zero,
        mul_one, zero_mul, add_zero, Complex.ofReal_mul, Complex.mul_re, sub_zero,
        Complex.re_ofNat, Complex.im_ofNat] at him
      rw [frameAngle_mem c d hi, frameAngle_mem c d hj] at him
      have hi' : (i : ℝ) < n := by exact_mod_cast i.isLt
      have hj' : (j : ℝ) < n := by exact_mod_cast j.isLt
      have hi0 : (0 : ℝ) ≤ i := by positivity
      have hj0 : (0 : ℝ) ≤ j := by positivity
      have hs1 := hs.1
      have hs2 := hs.2
      have hbound : |s * ((i : ℝ) - j)| < Real.pi := by
        rw [abs_mul, abs_of_pos hs1]
        have h1 : |(i : ℝ) - j| < (n : ℝ) + 1 := by
          rw [abs_lt]
          constructor <;> linarith
        calc s * |(i : ℝ) - j| ≤ s * ((n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left h1.le hs1.le
          _ < Real.pi / ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
              mul_lt_mul_of_pos_right hs2 (by positivity)
          _ = Real.pi := div_mul_cancel₀ _ (by positivity)
      have hk2 : s * ((i : ℝ) - j) = k * (2 * Real.pi) := by linarith
      have hk0 : k = 0 := by
        by_contra hk0
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hk0
        have h2 : |s * ((i : ℝ) - j)| = |(k : ℝ)| * (2 * Real.pi) := by
          rw [hk2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      rw [hk0, Int.cast_zero, zero_mul] at hk2
      rcases mul_eq_zero.mp hk2 with h | h
      · exact absurd h hs1.ne'
      · exact hij (Fin.ext (by exact_mod_cast sub_eq_zero.mp h))
    · have hcont : Continuous fun s : ℝ =>
          d i * frameRotation c d s i - d j * frameRotation c d s j :=
        (continuous_const.mul (continuous_frameRotation c d i)).sub
          (continuous_const.mul (continuous_frameRotation c d j))
      have h0 : d i * frameRotation c d 0 i - d j * frameRotation c d 0 j ≠ 0 := by
        rw [frameRotation_zero, frameRotation_zero, mul_one, mul_one]
        exact sub_ne_zero.mpr hdij
      filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.eventually_ne h0)] with s hs _
      exact sub_ne_zero.mp hs
  have hall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j : Fin n,
      i ≠ j → d i * frameRotation c d s i ≠ d j * frameRotation c d s j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => key i j
  filter_upwards [hall] with s hs i j hij
  by_contra hne
  exact hs i j hne hij

/-- In an eigenframe of a similitude, two different indices carry the same eigenvalue
only when it is self-paired. -/
theorem normSq_eq_of_eq_of_ne {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    (hr : n ≤ r + 1) (hc : c ≠ 0)
    (hA : Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r)
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU : A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d) {i j : Fin n} (hij : i ≠ j)
    (hd : d i = d j) : Complex.normSq (d i) = c := by
  by_contra hi
  obtain ⟨i₁, h10, hi₁, -, hpair, hS⟩ := exists_hyperbolic_partner hr hc hA U hU hi
  have hj : Complex.normSq (d j) ≠ c := hd ▸ hi
  rcases hS j hj with h | h
  · exact hij h.symm
  · subst h
    rw [← hd] at hpair
    exact hi ((star_mul_self_eq_iff _ _).mp hpair)

end Rotation

section Split

variable {n : ℕ}

/-- The diagonal of the split torus of a hyperbolic pair `i₀, i₁`: `r` at `i₀`,
`conj(r)⁻¹` at `i₁`, and `1` elsewhere. -/
def splitDiagonal (i₀ i₁ : Fin n) (r : ℂ) (k : Fin n) : ℂ :=
  if k = i₀ then r else if k = i₁ then (star r)⁻¹ else 1

theorem splitDiagonal_left {i₀ i₁ : Fin n} (r : ℂ) : splitDiagonal i₀ i₁ r i₀ = r := by
  simp [splitDiagonal]

theorem splitDiagonal_right {i₀ i₁ : Fin n} (h : i₁ ≠ i₀) (r : ℂ) :
    splitDiagonal i₀ i₁ r i₁ = (star r)⁻¹ := by
  simp [splitDiagonal, h]

theorem splitDiagonal_other {i₀ i₁ k : Fin n} (h₀ : k ≠ i₀) (h₁ : k ≠ i₁) (r : ℂ) :
    splitDiagonal i₀ i₁ r k = 1 := by
  simp [splitDiagonal, h₀, h₁]

/-- The split diagonal preserves the normal form of the Gram matrix when `i₀` and `i₁` are
exactly the indices that are not self-paired. -/
theorem similitudeFrameGram_splitDiagonal {c : ℝ} {d : Fin n → ℂ} {i₀ i₁ : Fin n}
    (h10 : i₁ ≠ i₀) (hi₀ : Complex.normSq (d i₀) ≠ c) (hi₁ : Complex.normSq (d i₁) ≠ c)
    (hS : ∀ k, Complex.normSq (d k) ≠ c → k = i₀ ∨ k = i₁) {r : ℂ} (hr : r ≠ 0) (i j : Fin n)
    (h : similitudeFrameGram c d i j ≠ 0) :
    star (splitDiagonal i₀ i₁ r i) * splitDiagonal i₀ i₁ r j = 1 := by
  simp only [similitudeFrameGram, Matrix.of_apply] at h
  by_cases hi : Complex.normSq (d i) = c
  · rw [ite_eq_left hi] at h
    have hij : i = j := by
      by_contra hij
      exact h (ite_eq_right hij)
    subst hij
    have h0 : i ≠ i₀ := fun e => hi₀ (e ▸ hi)
    have h1 : i ≠ i₁ := fun e => hi₁ (e ▸ hi)
    rw [splitDiagonal_other h0 h1, star_one, one_mul]
  · rw [ite_eq_right hi] at h
    have hj : Complex.normSq (d j) ≠ c := fun hj => h (ite_eq_left (Or.inl hj))
    have hij : i ≠ j := fun e => h (ite_eq_left (Or.inr e))
    have hsr : star r ≠ 0 := star_ne_zero.mpr hr
    rcases hS i hi with rfl | rfl <;> rcases hS j hj with rfl | rfl
    · exact absurd rfl hij
    · rw [splitDiagonal_left, splitDiagonal_right h10, mul_inv_cancel₀ hsr]
    · rw [splitDiagonal_right h10, splitDiagonal_left, star_inv₀, star_star,
        inv_mul_cancel₀ hr]
    · exact absurd rfl hij

end Split

section Lagrange

variable {n : ℕ}

/-- The product `∏ (X - μ)` over a list of scalars `μ`, in the order of the list. -/
def linearProduct (X : Matrix (Fin n) (Fin n) ℂ) (l : List ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (l.map fun μ => X - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod

theorem linearProduct_conj (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ)
    (l : List ℂ) :
    linearProduct ((U : Matrix (Fin n) (Fin n) ℂ) * X *
        ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) l =
      (U : Matrix (Fin n) (Fin n) ℂ) * linearProduct X l * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
  induction l with
  | nil => simp [linearProduct]
  | cons μ l ih =>
    simp only [linearProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    have h1 : (U : Matrix (Fin n) (Fin n) ℂ) * X *
        ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) -
          μ • (1 : Matrix (Fin n) (Fin n) ℂ) =
        U * (X - μ • 1) * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
      rw [mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.mul_inv]
    rw [h1]
    simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem linearProduct_diagonal (v : Fin n → ℂ) (l : List ℂ) :
    linearProduct (diagonal v) l = diagonal fun i => (l.map fun μ => v i - μ).prod := by
  induction l with
  | nil => simp [linearProduct]
  | cons μ l ih =>
    simp only [linearProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    have h1 : diagonal v - μ • (1 : Matrix (Fin n) (Fin n) ℂ) = diagonal fun i => v i - μ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [h1, diagonal_mul_diagonal]

/-- The product over a finite set of indices of the factors `X - λ k`. -/
def indexProduct (X : Matrix (Fin n) (Fin n) ℂ) (s : Finset (Fin n)) (v : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  linearProduct X (s.toList.map v)

theorem indexProduct_diagonal (v : Fin n → ℂ) (s : Finset (Fin n)) :
    indexProduct (diagonal v) s v = diagonal fun i => ∏ k ∈ s, (v i - v k) := by
  rw [indexProduct, linearProduct_diagonal]
  congr 1
  funext i
  rw [List.map_map]
  exact Finset.prod_map_toList s fun k => v i - v k

theorem indexProduct_conj (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset (Fin n)) (v : Fin n → ℂ) :
    indexProduct ((U : Matrix (Fin n) (Fin n) ℂ) * X *
        ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) s v =
      (U : Matrix (Fin n) (Fin n) ℂ) * indexProduct X s v * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ) :=
  linearProduct_conj U X _

/-- **Lagrange formula for a two-point modification.** If `w` equals `1` away from the
distinct indices `i₀, i₁`, then `diag(w)` is `1 + a ∏_{k ≠ i₀} (diag(v) - v k) +
b ∏_{k ≠ i₁} (diag(v) - v k)` with explicit scalars `a`, `b`. -/
theorem diagonal_eq_lagrange (v w : Fin n → ℂ) {i₀ i₁ : Fin n} (h10 : i₁ ≠ i₀)
    (hw : ∀ k, k ≠ i₀ → k ≠ i₁ → w k = 1)
    (h₀ : ∏ k ∈ Finset.univ.erase i₀, (v i₀ - v k) ≠ 0)
    (h₁ : ∏ k ∈ Finset.univ.erase i₁, (v i₁ - v k) ≠ 0) :
    diagonal w = 1 +
      ((w i₀ - 1) / ∏ k ∈ Finset.univ.erase i₀, (v i₀ - v k)) •
        indexProduct (diagonal v) (Finset.univ.erase i₀) v +
      ((w i₁ - 1) / ∏ k ∈ Finset.univ.erase i₁, (v i₁ - v k)) •
        indexProduct (diagonal v) (Finset.univ.erase i₁) v := by
  rw [indexProduct_diagonal, indexProduct_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, Matrix.one_apply_eq,
      smul_eq_mul]
    by_cases hi0 : i = i₀
    · subst hi0
      have hz : ∏ k ∈ Finset.univ.erase i₁, (v i - v k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h10, Finset.mem_univ _⟩) (sub_self _)
      rw [hz, mul_zero, add_zero, div_mul_cancel₀ _ h₀]
      ring
    · have hz : ∏ k ∈ Finset.univ.erase i₀, (v i - v k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩) (sub_self _)
      rw [hz, mul_zero, add_zero]
      by_cases hi1 : i = i₁
      · subst hi1
        rw [div_mul_cancel₀ _ h₁]
        ring
      · have hz' : ∏ k ∈ Finset.univ.erase i₁, (v i - v k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩) (sub_self _)
        rw [hz', mul_zero, add_zero, hw i hi0 hi1]
  · simp [hij]

end Lagrange

section Norms

open scoped Matrix.Norms.Operator

variable {n : ℕ}

theorem norm_one_matrix_le : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, linfty_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ => by simp

theorem norm_linearProduct_le (X : Matrix (Fin n) (Fin n) ℂ) (l : List ℂ) :
    ‖linearProduct X l‖ ≤ (l.map fun μ => ‖X‖ + ‖μ‖).prod := by
  induction l with
  | nil => simpa [linearProduct] using norm_one_matrix_le
  | cons μ l ih =>
    simp only [linearProduct, List.map_cons, List.prod_cons] at ih ⊢
    have h1 : ‖X - μ • (1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ ‖X‖ + ‖μ‖ := by
      calc ‖X - μ • (1 : Matrix (Fin n) (Fin n) ℂ)‖
          ≤ ‖X‖ + ‖μ • (1 : Matrix (Fin n) (Fin n) ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖X‖ + ‖μ‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
            gcongr
            exact norm_smul_le _ _
        _ ≤ ‖X‖ + ‖μ‖ * 1 := by
            gcongr
            exact norm_one_matrix_le
        _ = ‖X‖ + ‖μ‖ := by rw [mul_one]
    calc ‖(X - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (l.map fun μ => X - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod‖
        ≤ ‖X - μ • (1 : Matrix (Fin n) (Fin n) ℂ)‖ *
          ‖(l.map fun μ => X - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod‖ := norm_mul_le _ _
      _ ≤ (‖X‖ + ‖μ‖) * (l.map fun μ => ‖X‖ + ‖μ‖).prod :=
          mul_le_mul h1 ih (norm_nonneg _) (by positivity)

theorem norm_indexProduct_le (X : Matrix (Fin n) (Fin n) ℂ) (s : Finset (Fin n))
    (v : Fin n → ℂ) : ‖indexProduct X s v‖ ≤ ∏ k ∈ s, (‖X‖ + ‖v k‖) := by
  have h := norm_linearProduct_le X (s.toList.map v)
  rw [List.map_map] at h
  rwa [indexProduct, ← Finset.prod_map_toList s fun k => ‖X‖ + ‖v k‖]

/-- **Uniform bound for conjugates of a two-point modification.** If `t = U diag(v) U⁻¹`
and `y = U diag(w) U⁻¹` with `w = 1` off the indices `i₀ ≠ i₁`, then every conjugate
`V⁻¹ y V` is bounded in terms of the conjugate `V⁻¹ t V`, the eigenvalues and the
denominators of the Lagrange formula. -/
theorem norm_conj_le_of_lagrange (U V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (v w : Fin n → ℂ)
    {i₀ i₁ : Fin n} (h10 : i₁ ≠ i₀) (hw : ∀ k, k ≠ i₀ → k ≠ i₁ → w k = 1)
    (h₀ : ∏ k ∈ Finset.univ.erase i₀, (v i₀ - v k) ≠ 0)
    (h₁ : ∏ k ∈ Finset.univ.erase i₁, (v i₁ - v k) ≠ 0) :
    ‖((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
        (U * diagonal w * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) *
          V‖ ≤
      1 + ‖(w i₀ - 1) / ∏ k ∈ Finset.univ.erase i₀, (v i₀ - v k)‖ *
          ∏ k ∈ Finset.univ.erase i₀,
            (‖((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
              (U * diagonal v * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
                Matrix (Fin n) (Fin n) ℂ)) * V‖ + ‖v k‖) +
        ‖(w i₁ - 1) / ∏ k ∈ Finset.univ.erase i₁, (v i₁ - v k)‖ *
          ∏ k ∈ Finset.univ.erase i₁,
            (‖((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
              (U * diagonal v * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
                Matrix (Fin n) (Fin n) ℂ)) * V‖ + ‖v k‖) := by
  set W : (Matrix (Fin n) (Fin n) ℂ)ˣ := V⁻¹ * U with hW
  have hWinv : ((W⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
      ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * V := by
    rw [hW, _root_.mul_inv_rev, inv_inv, Units.val_mul]
  have hconj : ∀ Y : Matrix (Fin n) (Fin n) ℂ,
      ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
          (U * Y * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) * V =
        W * Y * ((W⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    intro Y
    rw [hWinv, hW, Units.val_mul]
    simp only [mul_assoc]
  rw [hconj, hconj, diagonal_eq_lagrange v w h10 hw h₀ h₁]
  rw [mul_add, mul_add, add_mul, add_mul, mul_one, Units.mul_inv, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← indexProduct_conj,
    ← indexProduct_conj]
  refine (norm_add₃_le).trans ?_
  gcongr
  · exact norm_one_matrix_le
  · exact (norm_smul_le _ _).trans (by gcongr; exact norm_indexProduct_le _ _ _)
  · exact (norm_smul_le _ _).trans (by gcongr; exact norm_indexProduct_le _ _ _)

end Norms

end Langlands.Shimura
