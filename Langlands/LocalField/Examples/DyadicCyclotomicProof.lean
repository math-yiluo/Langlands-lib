import Langlands.LocalField.Examples.DyadicCyclotomic

/-! # Norms of units and small skew elements in the dyadic cyclotomic tower -/

noncomputable section

namespace Langlands.LocalField.DyadicCyclotomic

open FML (ord)

/-! ## The cyclotomic generators -/

theorem c_apply (x : E) : c x = star x := rfl

theorem w_eq : w = 1 - zeta := by simp [zeta]

theorem w_sq : w ^ 2 = -(algebraMap F E d) + algebraMap F E d * w := by
  rw [w, sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_neg]

theorem map_d : algebraMap F E d = 2 - algebraMap F E sqrtTwo := by
  exact (map_sub (algebraMap F E) 2 sqrtTwo).trans (by rw [map_ofNat])

theorem zeta_sq : zeta ^ 2 = algebraMap F E sqrtTwo * zeta - 1 := by
  have h := w_sq
  rw [map_d] at h
  unfold zeta
  linear_combination h

theorem i_sq : i ^ 2 = -1 := by
  have hs : (algebraMap F E sqrtTwo) ^ 2 = 2 := by rw [← map_pow, sqrtTwo_sq, map_ofNat]
  unfold i
  rw [zeta_sq, sub_sq, mul_pow, hs, zeta_sq]
  ring

/-- The shifted generator really comes from a primitive eighth root. -/
theorem zeta_isPrimitiveRoot : IsPrimitiveRoot zeta 8 := by
  have h : zeta ^ 4 = -1 := by rw [show 4 = 2 * 2 by rfl, pow_mul]; exact i_sq
  have ho : orderOf zeta = 8 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 2)
    · change zeta ^ 4 ≠ 1
      rw [h]
      norm_num
    · change zeta ^ (4 * 2) = 1
      rw [pow_mul, h]
      norm_num
  exact ho ▸ IsPrimitiveRoot.orderOf zeta

theorem adjoin_sqrtTwo : Algebra.adjoin ℚ_[2] {sqrtTwo} = ⊤ :=
  QuadraticAlgebra.adjoin_omega_eq_top

theorem map_sqrtTwo : algebraMap F E sqrtTwo = zeta - zeta ^ 3 := by
  have hs : (algebraMap F E sqrtTwo) ^ 2 = 2 := by rw [← map_pow, sqrtTwo_sq, map_ofNat]
  linear_combination (zeta + algebraMap F E sqrtTwo) * zeta_sq + zeta * hs

/-- The primitive eighth root generates the entire tower over the ground field. -/
theorem adjoin_zeta :
    letI := Algebra.compHom E (algebraMap ℚ_[2] F)
    Algebra.adjoin ℚ_[2] {zeta} = ⊤ := by
  let := Algebra.compHom E (algebraMap ℚ_[2] F)
  let S := Algebra.adjoin ℚ_[2] ({zeta} : Set E)
  have hz : zeta ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hs : algebraMap F E sqrtTwo ∈ S := by
    rw [map_sqrtTwo]
    exact S.sub_mem hz (S.pow_mem hz 3)
  have hF (a : F) : algebraMap F E a ∈ S := by
    have hm (b : ℚ_[2]) : algebraMap F E (algebraMap ℚ_[2] F b) ∈ S := S.algebraMap_mem b
    have ha : algebraMap ℚ_[2] F a.re + algebraMap ℚ_[2] F a.im * sqrtTwo = a := by
      simpa only [Algebra.smul_def, mul_one, sqrtTwo] using QuadraticAlgebra.re_smul_add_im_smul a
    rw [← ha, map_add, map_mul]
    exact S.add_mem (hm _) (S.mul_mem (hm _) hs)
  apply top_unique
  intro x _
  have hx : algebraMap F E x.re + algebraMap F E x.im * w = x := by
    simpa only [Algebra.smul_def, mul_one, w] using QuadraticAlgebra.re_smul_add_im_smul x
  rw [← hx, w_eq]
  exact S.add_mem (hF _) (S.mul_mem (hF _) (S.sub_mem S.one_mem hz))

theorem c_zeta : c zeta = algebraMap F E sqrtTwo - zeta := by
  have hw : c w = algebraMap F E d - w := by
    ext <;> simp [c_apply, w]
  rw [zeta, map_sub, map_one, hw, map_d]
  ring

theorem c_i : c i = -i := by
  have hs : (algebraMap F E sqrtTwo) ^ 2 = 2 := by rw [← map_pow, sqrtTwo_sq, map_ofNat]
  rw [i, map_pow, c_zeta, sub_sq, hs, zeta_sq]
  ring

theorem c_ne_refl : c ≠ AlgEquiv.refl := by
  intro h
  have he := c_i
  rw [h] at he
  change i = -i at he
  have hi : i = 0 := by linear_combination he / 2
  have := i_sq
  rw [hi] at this
  norm_num at this

/-! ## Order and norm comparisons -/

theorem norm_eq (x : E) : Algebra.norm F x = x.norm :=
  QuadraticAlgebra.det_toLinearMap_eq_norm x

theorem mul_c (x : E) : x * c x = algebraMap F E x.norm :=
  (QuadraticAlgebra.algebraMap_norm_eq_mul_star x).symm

theorem norm_w : Algebra.norm F w = d := by
  rw [norm_eq]
  simp [w, QuadraticAlgebra.norm_def]

theorem ord_norm_w : ord F (Algebra.norm F w) = 1 := by rw [norm_w, ord_d]

theorem map_norm_le_iff (a b : F) :
    ‖algebraMap F E a‖ ≤ ‖algebraMap F E b‖ ↔ ord F b ≤ ord F a := by
  rw [FML.ord_le_ord_iff]
  exact FiniteExtension.algebraMap_vle_iff F E a b

theorem map_norm_lt_iff (a b : F) :
    ‖algebraMap F E a‖ < ‖algebraMap F E b‖ ↔ ord F b < ord F a := by
  rw [← not_le, map_norm_le_iff, not_le]

theorem norm_two : 0 < ‖(2 : E)‖ ∧ ‖(2 : E)‖ < 1 := by
  refine ⟨norm_pos_iff.mpr two_ne_zero, ?_⟩
  simpa [map_ofNat] using (map_norm_lt_iff 2 1).mpr (by simp)

theorem norm_w_mul_c : ‖(2 : E)‖ < ‖w * c w‖ ∧ ‖w * c w‖ < 1 := by
  rw [mul_c, ← norm_eq, norm_w]
  exact ⟨by simpa [map_ofNat] using (map_norm_lt_iff 2 d).mpr (by simp),
    by simpa using (map_norm_lt_iff d 1).mpr (by simp)⟩

/-! ## Unit coordinates and the residue field -/

private theorem min_eq_zero_iff (m n : WithTop ℤ) :
    min (m + m) (1 + n + n) = 0 ↔ m = 0 ∧ 0 ≤ n := by
  cases m with
  | top =>
    cases n with
    | top => simp
    | coe b =>
      simp only [WithTop.top_add, min_top_left, WithTop.top_ne_zero, false_and, iff_false]
      norm_cast
      omega
  | coe a =>
    cases n with
    | top =>
      simp only [WithTop.add_top, min_top_right, le_top, and_true]
      norm_cast
      omega
    | coe b =>
      norm_cast
      rw [min_def]
      split_ifs <;> omega

/-- A unit of `F` has a dyadic unit as its first coordinate. -/
theorem ord_eq_zero_iff (a : F) :
    ord F a = 0 ↔ ord ℚ_[2] a.re = 0 ∧ 0 ≤ ord ℚ_[2] a.im := by
  have h : ord F a = ord F 1 ↔ ord ℚ_[2] a.norm = ord ℚ_[2] (1 : F).norm := by
    rw [le_antisymm_iff, le_antisymm_iff, ord_le_iff, ord_le_iff]
  rw [FML.ord_one, map_one, FML.ord_one] at h
  rw [h, ord_quadraticNorm ord_two_padic (by simp), min_eq_zero_iff]

/-- In the `w` basis the constant coefficient of a unit is a unit. -/
theorem norm_eq_one_iff (x : E) :
    ‖x‖ = 1 ↔ ord F x.re = 0 ∧ 0 ≤ ord F x.im := by
  have h : ‖x‖ = ‖(1 : E)‖ ↔ ord F x.norm = ord F (1 : E).norm := by
    rw [le_antisymm_iff, le_antisymm_iff, quadratic_norm_le_iff (-d) d,
      quadratic_norm_le_iff (-d) d, and_comm]
  rw [norm_one, map_one, FML.ord_one] at h
  have hd : ord F (-d) = 1 := by simp
  rw [h, ord_quadraticNorm hd ord_d.ge, min_eq_zero_iff]

private theorem padic_lt_one_iff (x : ℚ_[2]) : ‖x‖ < 1 ↔ 0 < ord ℚ_[2] x := by
  rw [← FML.ord_one ℚ_[2], FML.ord_lt_ord_iff, Padic.mulValuation.vlt_iff_lt,
    ← Padic.norm_lt_norm_iff_mulValuation_lt, norm_one]

private theorem padic_unit_sub_one {a : ℚ_[2]} (ha : ord ℚ_[2] a = 0) :
    0 < ord ℚ_[2] (a - 1) := by
  have hle : ‖a‖ ≤ 1 := by
    rw [← not_lt, ← norm_one (α := ℚ_[2]), Padic.norm_lt_norm_iff_mulValuation_lt,
      ← Padic.mulValuation.vlt_iff_lt, ← FML.ord_lt_ord_iff, FML.ord_one, ha]
    exact lt_irrefl _
  let u : ℤ_[2] := ⟨a, hle⟩
  have h := u.norm_sub_zmodRepr_lt_one
  have hlt := u.zmodRepr_lt_p
  have he : u.zmodRepr = 0 ∨ u.zmodRepr = 1 := by omega
  rcases he with he | he
  · rw [he, Nat.cast_zero, sub_zero] at h
    have h' := (padic_lt_one_iff a).mp h
    rw [ha] at h'
    exact (lt_irrefl _ h').elim
  · rw [he, Nat.cast_one] at h
    exact (padic_lt_one_iff (a - 1)).mp h

private theorem one_le_ord {t : WithTop ℤ} (ht : 0 < t) : 1 ≤ t := by
  cases t with
  | top => simp
  | coe n => norm_cast at ht ⊢

/-- Reduction of each `F`-unit is one. -/
theorem unit_sub_one {a : F} (ha : ord F a = 0) : 1 ≤ ord F (a - 1) := by
  obtain ⟨hr, hi⟩ := (ord_eq_zero_iff a).mp ha
  have hp := padic_unit_sub_one hr
  apply one_le_ord
  rw [ord_pos_iff, ord_quadraticNorm ord_two_padic (by simp), QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, sub_zero,
    lt_min_iff]
  constructor
  · exact hp.trans_le (le_add_of_nonneg_right hp.le)
  · exact (zero_lt_one.trans_le (le_add_of_nonneg_right hi)).trans_le
      (le_add_of_nonneg_right hi)

private theorem ord_sum_ge {a b : F} {m : WithTop ℤ} (ha : m ≤ ord F a) (hb : m ≤ ord F b) :
    m ≤ ord F (a + b) := (le_min ha hb).trans (FML.ord_add F _ _)

private theorem unit_add_one {a : F} (ha : ord F a = 0) : 1 ≤ ord F (a + 1) := by
  rw [show a + 1 = a - 1 + 2 by ring]
  exact ord_sum_ge (unit_sub_one ha) (by simp)

private theorem one_le_ord_cross {a b : F} (ha : ord F a = 0) (hb : 0 ≤ ord F b) :
    1 ≤ ord F (b * (a + b)) := by
  rw [FML.ord_mul]
  rcases hb.eq_or_lt with hb | hb
  · rw [← hb, zero_add, show a + b = (a - 1) + (b + 1) by ring]
    exact ord_sum_ge (unit_sub_one ha) (unit_add_one hb.symm)
  · exact (one_le_ord hb).trans (le_add_of_nonneg_right (ord_sum_ge ha.ge hb.le))

/-- The field norm of a unit lies in `1 + 2 𝒪_F`. -/
theorem two_le_ord_norm_sub_one {x : E} (hx : ‖x‖ = 1) :
    2 ≤ ord F (Algebra.norm F x - 1) := by
  obtain ⟨ha, hb⟩ := (norm_eq_one_iff x).mp hx
  have he : Algebra.norm F x - 1 =
      (x.re - 1) * (x.re + 1) + d * (x.im * (x.re + x.im)) := by
    rw [norm_eq, QuadraticAlgebra.norm_def]
    ring
  rw [he, show (2 : WithTop ℤ) = 1 + 1 by norm_num]
  apply ord_sum_ge
  · rw [FML.ord_mul]
    exact add_le_add (unit_sub_one ha) (unit_add_one ha)
  · rw [FML.ord_mul, ord_d]
    exact add_le_add le_rfl (one_le_ord_cross ha hb)

/-- Norm congruence expressed entirely in the spectral field `E`. -/
theorem unit_norm_congruence (x : E) (hx : ‖x‖ = 1) : ‖x * c x - 1‖ ≤ ‖(2 : E)‖ := by
  have h := (map_norm_le_iff (Algebra.norm F x - 1) 2).mpr
    (by rw [ord_two]; exact two_le_ord_norm_sub_one hx)
  rw [mul_c]
  simpa only [map_sub, map_one, map_ofNat, norm_eq] using h

/-! ## The skew line -/

/-- A fixed element is the image of its constant coordinate. -/
theorem fixed_eq_map {x : E} (hx : c x = x) : x = algebraMap F E x.re := by
  have h : -x.im = x.im := congrArg QuadraticAlgebra.im hx
  have hi : x.im = 0 := by linear_combination -h / 2
  ext <;> simp [hi]

theorem norm_i : ‖i‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg i) (two_ne_zero : (2 : ℕ) ≠ 0),
    ← norm_pow, i_sq, norm_neg, norm_one]

/-- Multiplication by `i` brings a skew element into `F` without changing its norm. -/
theorem skew_bound (x : E) (hx : c x = -x) (h : ‖x‖ < 1) : ‖x‖ ^ 2 ≤ ‖(2 : E)‖ := by
  obtain ⟨a, ha⟩ : ∃ a : F, ‖x‖ = ‖algebraMap F E a‖ := by
    refine ⟨(x * i).re, ?_⟩
    have he : c (x * i) = x * i := by rw [map_mul, hx, c_i, neg_mul_neg]
    rw [← fixed_eq_map he, norm_mul, norm_i, mul_one]
  rw [ha] at h ⊢
  have hp : 0 < ord F a := by
    have hs := (map_norm_lt_iff a 1).mp (by simpa using h)
    simpa using hs
  have hs : ord F 2 ≤ ord F (a * a) := by
    rw [ord_two, FML.ord_mul, show (2 : WithTop ℤ) = 1 + 1 by norm_num]
    exact add_le_add (one_le_ord hp) (one_le_ord hp)
  simpa only [map_mul, norm_mul, map_ofNat, sq] using (map_norm_le_iff _ _).mpr hs

/-- All the local arithmetic inequalities for the dyadic cyclotomic example. -/
theorem normCongruence : NormCongruenceStatement :=
  ⟨c_ne_refl, c_i, i_sq, ord_norm_w, norm_two, norm_w_mul_c, unit_norm_congruence, skew_bound⟩

end Langlands.LocalField.DyadicCyclotomic
