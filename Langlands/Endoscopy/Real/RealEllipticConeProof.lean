import Langlands.Endoscopy.Real.RealEllipticConeStatement

/-! # Real transversality of the type D principal section at the lowering element -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticFiltration EllipticKilling EllipticTriple EllipticToral
  EllipticPosition EllipticCone

attribute [local instance 100] LieRing.ofAssociativeRing

namespace EllipticCone

variable {m : ℕ} {X Y H E F : algebra m}

private theorem rational_zero : Rational (0 : algebra m) := by
  intro i j
  exact star_zero ℂ

private theorem Rational.sub (hx : Rational X) (hy : Rational Y) : Rational (X - Y) := by
  intro i j
  rw [show matrix (X - Y) = matrix X - matrix Y from map_sub LinearMap.toMatrix' X.val Y.val,
    Matrix.sub_apply, star_sub, hx, hy, Matrix.sub_apply]

private theorem Rational.div_int (hx : Rational X) (b : ℤ) : Rational ((b : ℂ)⁻¹ • X) := by
  intro i j
  rw [show matrix ((b : ℂ)⁻¹ • X) = (b : ℂ)⁻¹ • matrix X from
    map_smul LinearMap.toMatrix' _ X.val, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, star_mul, hx, mul_comm]
  simp

private theorem Rational.lie (hx : Rational X) (hy : Rational Y) : Rational ⁅X,Y⁆ := by
  intro i j
  rw [matrix_lie, Matrix.sub_apply, star_sub, Matrix.sub_apply,
    EllipticVector.permute_mul, EllipticVector.permute_mul]
  unfold Rational at hx hy
  simp only [Matrix.mul_apply, star_sum, star_mul, hx, hy, mul_comm]

private theorem grade_realIndex (i : Index m) : grade (realIndex m i) = grade i := by
  unfold realIndex
  split
  · rcases i with (_ | i) | (_ | i) <;>
      simp [Equiv.swap_apply_def, EllipticFiltration.grade, EllipticWord.level]
  rfl

private theorem Rational.part (hx : Rational X) (d : ℤ) : Rational (EllipticTriple.part d X) := by
  intro i j
  rw [matrix_part, matrix_part, grade_realIndex, grade_realIndex]
  split <;> simp [hx i j]

private theorem matrix_sum (s : Finset ℤ) (Z : ℤ → algebra m) (i j : Index m) :
    matrix (∑ d ∈ s, Z d) i j = ∑ d ∈ s, matrix (Z d) i j := by
  let A := LinearMap.toMatrix'.toLinearMap.comp (algebra m).toSubmodule.subtype
  change A (∑ d ∈ s, Z d) i j = ∑ d ∈ s, A (Z d) i j
  rw [map_sum, Matrix.sum_apply]

private theorem rational_sum (s : Finset ℤ) (Z : ℤ → algebra m) (hz : ∀ d, Rational (Z d)) :
    Rational (∑ d ∈ s, Z d) := by
  intro i j
  unfold Rational at hz
  simp only [matrix_sum, star_sum, hz]

private theorem grade_difference_bounds (i j : Index m) :
    -(2 * (m : ℤ)) ≤ grade i - grade j ∧ grade i - grade j ≤ 2 * m := by
  have hi := grade_le i
  have hj := grade_le j
  have hi' := grade_le i.swap
  have hj' := grade_le j.swap
  rw [grade_swap] at hi' hj'
  omega

private theorem sum_part (X : algebra m) :
    (∑ d ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m), part d X) = X := by
  apply matrix_injective
  ext i j
  rw [matrix_sum, Finset.sum_eq_single_of_mem (grade i - grade j)
    (Finset.mem_Icc.mpr (grade_difference_bounds i j))]
  · simp
  intro d _ hd
  simp [Ne.symm hd]

private theorem weight_bound {d : ℤ} (hw : ⁅grading m,X⁆ = (d : ℂ) • X)
    (hx : X ≠ 0) : -4 * (m : ℤ) ≤ d ∧ d ≤ 4 * m := by
  obtain ⟨i,j,hij⟩ : ∃ i j, matrix X i j ≠ 0 := by
    by_contra! h
    apply hx
    apply matrix_injective
    ext i j
    exact h i j
  have he := bracket X i j
  rw [hw, show matrix ((d : ℂ) • X) = (d : ℂ) • matrix X from
    map_smul LinearMap.toMatrix' _ X.val, Matrix.smul_apply, smul_eq_mul] at he
  have hd : d = 2 * (grade i - grade j) := by exact_mod_cast mul_right_cancel₀ hij he
  have := grade_difference_bounds i j
  omega

private theorem raise_weight (t : IsSl2Triple H E F) {d : ℤ}
    (hw : ⁅H,X⁆ = (d : ℂ) • X) : ⁅H,⁅E,X⁆⁆ = ((d + 2 : ℤ) : ℂ) • ⁅E,X⁆ := by
  rw [leibniz_lie, t.lie_h_e_smul ℂ, smul_lie, hw, lie_smul, ← add_smul, Int.cast_add,
    Int.cast_ofNat, add_comm]

/-- Solve the shifted equation on positive weights by first solving one weight
step higher. The shift grows at each step. -/
private theorem solve_shift (t : IsSl2Triple H E F) (he : Rational E) (hf : Rational F)
    (hh : H = grading m ∨ H = -grading m) (n : ℕ) {d a : ℤ}
    (hn : 4 * (m : ℤ) < d + n) (hd : 0 < d) (ha : 0 ≤ a)
    (hx : Rational X) (hw : ⁅H,X⁆ = (d : ℂ) • X) :
    ∃ Y : algebra m, Rational Y ∧ ⁅H,Y⁆ = (d : ℂ) • Y ∧ ⁅E,⁅F,Y⁆⁆ + (a : ℂ) • Y = X := by
  induction n generalizing d a X with
  | zero =>
    have hz : X = 0 := by
      by_contra hne
      rcases hh with rfl | rfl
      · have := weight_bound hw hne
        omega
      · have hw' : ⁅grading m,X⁆ = ((-d : ℤ) : ℂ) • X := by
          rw [neg_lie] at hw
          rw [Int.cast_neg, neg_smul, ← hw, neg_neg]
        have := weight_bound hw' hne
        omega
    exact ⟨0, rational_zero, by simp, by simp [hz]⟩
  | succ n ih =>
    obtain ⟨U, hu, huw, hus⟩ := ih (d := d + 2) (a := d + a) (by omega) (by omega)
      (by omega) (he.lie hx) (raise_weight t hw)
    have hb : ((d + a : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show d + a ≠ 0 by omega)
    let Y := ((d + a : ℤ) : ℂ)⁻¹ • (X - ⁅F,U⁆)
    have hfw : ⁅H,⁅F,U⁆⁆ = (d : ℂ) • ⁅F,U⁆ := by
      rw [leibniz_lie, t.lie_lie_smul_f ℂ, neg_lie, smul_lie, huw, lie_smul,
        ← neg_smul, ← add_smul, Int.cast_add, Int.cast_ofNat, ← add_assoc, neg_add_cancel_comm]
    have hyw : ⁅H,Y⁆ = (d : ℂ) • Y := by
      unfold Y
      rw [lie_smul, lie_sub, hw, hfw, ← smul_sub, smul_comm]
    have hey : ⁅E,Y⁆ = U := by
      unfold Y
      rw [lie_smul, lie_sub, ← hus, add_sub_cancel_left, inv_smul_smul₀ hb]
    refine ⟨Y, (hx.sub (hf.lie hu)).div_int _, hyw, ?_⟩
    rw [leibniz_lie, t.lie_e_f, hyw, hey, add_right_comm, ← add_smul, ← Int.cast_add]
    exact (congrArg (· + ⁅F,U⁆) (smul_inv_smul₀ hb (X - ⁅F,U⁆))).trans (sub_add_cancel _ _)

private theorem solve_positive (t : IsSl2Triple H E F) (he : Rational E) (hf : Rational F)
    (hh : H = grading m ∨ H = -grading m) {d : ℤ} (hd : 0 < d)
    (hx : Rational X) (hw : ⁅H,X⁆ = (d : ℂ) • X) :
    ∃ Y : algebra m, Rational Y ∧ ⁅E,⁅F,Y⁆⁆ = X := by
  obtain ⟨Y, hy, _, h⟩ := solve_shift t he hf hh (4 * m) (a := 0) (by omega) hd le_rfl hx hw
  exact ⟨Y, hy, by simpa using h⟩

/-- Negative weights lie in the lowering image. At a nonnegative weight, match
its raised vector and leave a remainder centralizing the raising element. -/
private theorem decompose_weight (p : Principal E) {d : ℤ} (hx : Rational X)
    (hw : ⁅grading m,X⁆ = (d : ℂ) • X) :
    ∃ Y C : algebra m, Rational Y ∧ Rational C ∧ ⁅E,C⁆ = 0 ∧ ⁅Y,nilpotent m⁆ + C = X := by
  have he : Rational E := p.raising.quasi
  have hf : Rational (nilpotent m) := p.lowering.quasi
  suffices ∃ W : algebra m, Rational W ∧ ⁅E,⁅nilpotent m,W⁆⁆ = ⁅E,X⁆ by
    obtain ⟨W, hw', hew⟩ := this
    have hneg : Rational (-W) := by simpa only [zero_sub] using rational_zero.sub hw'
    exact ⟨-W, X - ⁅nilpotent m,W⁆, hneg, hx.sub (hf.lie hw'),
      by rw [lie_sub, hew, sub_self], by rw [neg_lie, lie_skew, add_sub_cancel]⟩
  by_cases hd : d < 0
  · have hw' : ⁅-grading m,X⁆ = ((-d : ℤ) : ℂ) • X := by rw [neg_lie, hw, Int.cast_neg, neg_smul]
    obtain ⟨Y, hy, h⟩ := solve_positive p.triple.symm hf he (.inr rfl) (neg_pos.mpr hd) hx hw'
    exact ⟨⁅E,Y⁆, he.lie hy, by rw [h]⟩
  exact solve_positive p.triple he hf (.inl rfl) (d := d + 2) (by omega) (he.lie hx)
    (raise_weight p.triple hw)

end EllipticCone

/-- The real tangent to the orbit and the direction of the principal section
span the real Lie algebra at the lowering element. -/
theorem realEllipticCone : RealEllipticConeStatement := by
  intro m _ E p T ht
  have pieces (d : ℤ) := decompose_weight p (d := 2 * d) (ht.part d)
    (by simpa using weight d T)
  choose X C hx hc hcentral hsum using pieces
  let s := Finset.Icc (-(2 * (m : ℤ))) (2 * m)
  refine ⟨∑ d ∈ s, X d, ∑ d ∈ s, C d, rational_sum _ _ hx, rational_sum _ _ hc, ?_, ?_⟩
  · simp only [lie_sum, hcentral, Finset.sum_const_zero]
  rw [sum_lie, ← Finset.sum_add_distrib]
  simp only [hsum, s, sum_part]

end Langlands.Endoscopy.Real
