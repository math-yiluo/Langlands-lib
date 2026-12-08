import Langlands.Algebra.RankOneMatrixRootBasis
import Langlands.Shimura.Unitary.HarrisWittBasis

/-! # Real coordinates for the positive Witt matrices -/

noncomputable section

open Matrix
open scoped Classical Matrix

set_option autoImplicit false

namespace Langlands.Algebra.RankOneMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)

local notation "Mat" => Matrix ι ι ℂ

private def transition : Mat :=
  Matrix.toLinAlgEquiv'.symm (wittBasis hab).toLinearMap

private theorem transition_apply (i j : ι) :
    transition hab i j =
      if i = a then (if j = a then 1 else 0) + (if j = b then 1 else 0)
      else if i = b then (if j = a then 1 else 0) - (if j = b then 1 else 0)
      else if i = j then 1 else 0 := by
  have h := congrFun (LinearMap.congr_fun
    (Matrix.toLinAlgEquiv'.apply_symm_apply (wittBasis hab).toLinearMap) (Pi.single j 1)) i
  rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply] at h
  change transition hab i j = _ at h
  rw [h]
  simp [wittBasis, Pi.single_apply, eq_comm]

/-- In the Witt basis the signature form pairs the endpoints with coefficient
two and is the identity on the middle block. -/
def wittGram (a b : ι) : Mat :=
  Matrix.of fun i j =>
    if i = a then (if j = b then 2 else 0)
    else if i = b then (if j = a then 2 else 0)
    else if i = j then 1 else 0

private theorem transition_star_mul (X : Mat) (i j : ι) :
    ((transition hab)ᴴ * X) i j =
      if i = a then X a j + X b j else if i = b then X a j - X b j else X i j := by
  have h (k : ι) : star (transition hab k i) =
      if i = a then (if k = a then 1 else 0) + (if k = b then 1 else 0)
      else if i = b then (if k = a then 1 else 0) - (if k = b then 1 else 0)
      else if k = i then 1 else 0 := by
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hka : k = a <;> by_cases hkb : k = b <;>
      simp_all [transition_apply, apply_ite, star_add, eq_comm]
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, h]
  by_cases hi : i = a
  · simp [hi, add_mul, Finset.sum_add_distrib, ite_mul]
  by_cases hj : i = b
  · simp [hj, hab.symm, sub_mul, Finset.sum_sub_distrib, ite_mul]
  simp [hi, hj, ite_mul]

private theorem transition_gram :
    (transition hab)ᴴ * signatureAt b * transition hab = wittGram a b := by
  rw [mul_assoc]
  ext i j
  rw [transition_star_mul]
  simp only [signatureAt, Matrix.diagonal_mul, wittGram, Matrix.of_apply, transition_apply]
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all [Ne.symm hab, eq_comm] <;> norm_num

private theorem wittConjugation_mul_transition (X : Mat) :
    wittConjugation hab X * transition hab = transition hab * X := by
  apply Matrix.toLinAlgEquiv'.injective
  simp only [map_mul, transition, AlgEquiv.apply_symm_apply, wittConjugation,
    AlgEquiv.trans_apply, LinearEquiv.conjAlgEquiv_apply]
  apply LinearMap.ext
  intro v
  simp [Module.End.mul_apply]

private theorem isUnit_transition : IsUnit (transition hab) := by
  let e := Matrix.toLinAlgEquiv' (n := ι) (R := ℂ)
  let Q := e.symm (wittBasis hab).symm.toLinearMap
  refine ⟨⟨transition hab, Q, ?_, ?_⟩, rfl⟩
  all_goals
    apply e.injective
    simp only [map_mul, map_one, transition, Q, e, AlgEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro v
    simp [Module.End.mul_apply]

theorem wittConjugation_skew_iff (X : Mat) :
    (wittConjugation hab X)ᴴ * signatureAt b + signatureAt b * wittConjugation hab X = 0 ↔
      Xᴴ * wittGram a b + wittGram a b * X = 0 := by
  let P := transition hab
  let Y := wittConjugation hab X
  have hp : Y * P = P * X := wittConjugation_mul_transition hab X
  have hg : Pᴴ * signatureAt b * P = wittGram a b := transition_gram hab
  have hm : Pᴴ * (Yᴴ * signatureAt b + signatureAt b * Y) * P =
      Xᴴ * wittGram a b + wittGram a b * X := calc
    _ = (Y * P)ᴴ * signatureAt b * P + Pᴴ * signatureAt b * (Y * P) := by
      simp only [Matrix.conjTranspose_mul, mul_add, add_mul, mul_assoc]
    _ = Xᴴ * (Pᴴ * signatureAt b * P) + (Pᴴ * signatureAt b * P) * X := by
      rw [hp, Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    _ = _ := by rw [hg]
  rw [← hm]
  constructor
  · intro h
    change Yᴴ * signatureAt b + signatureAt b * Y = 0 at h
    simp [h]
  · intro h
    obtain ⟨U, hU⟩ := isUnit_transition hab
    change (↑U : Mat) = P at hU
    rw [← hU] at h
    let V : Mat := ↑(U⁻¹ : Matˣ)
    have hUV : (U : Mat) * V = 1 := U.mul_inv
    have hVU : Vᴴ * (U : Mat)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hUV, Matrix.conjTranspose_one]
    change Yᴴ * signatureAt b + signatureAt b * Y = 0
    calc
      _ = Vᴴ * ((U : Mat)ᴴ * (Yᴴ * signatureAt b + signatureAt b * Y) * (U : Mat)) * V := by
        calc
          _ = (Vᴴ * (U : Mat)ᴴ) * (Yᴴ * signatureAt b + signatureAt b * Y) * ((U : Mat) * V) := by
            rw [hVU, hUV, one_mul, mul_one]
          _ = _ := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]

/-- In the signature basis the last entry depends on the four Witt endpoint
entries. -/
theorem wittConjugation_apply_right_right (X : Mat) :
    wittConjugation hab X b b = (X a a - X a b - X b a + X b b) / 2 := by
  let e (i : ι) : ι → ℂ := Pi.single i 1
  have hv : wittBasis hab ((2 : ℂ)⁻¹ • (e a - e b)) = e b := by
    ext i
    by_cases hia : i = a
    · subst i
      norm_num [e, wittBasis, Pi.single_apply, Pi.smul_apply, Pi.sub_apply, hab, hab.symm]
    by_cases hib : i = b
    · subst i
      norm_num [e, wittBasis, Pi.single_apply, Pi.smul_apply, Pi.sub_apply, hab, hab.symm]
    simp [e, wittBasis, Pi.single_apply, Pi.smul_apply, Pi.sub_apply, hia, hib]
  have h (x : ι → ℂ) : wittConjugation hab X *ᵥ wittBasis hab x = wittBasis hab (X *ᵥ x) := by
    change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
      ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' X))) (wittBasis hab x) = _
    simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]
  have hentry := congrFun (h ((2 : ℂ)⁻¹ • (e a - e b))) b
  rw [hv, Matrix.mulVec_single_one, Matrix.col_apply] at hentry
  rw [hentry]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_single_one, e]
  simp [wittBasis, hab.symm, Pi.smul_apply, Pi.sub_apply, Matrix.col_apply]
  ring

private theorem wittGram_mul (X : Mat) (i j : ι) :
    (wittGram a b * X) i j =
      if i = a then 2 * X b j else if i = b then 2 * X a j else X i j := by
  rw [Matrix.mul_apply]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [wittGram, ha, hb, ite_mul]

private theorem mul_wittGram (X : Mat) (i j : ι) :
    (X * wittGram a b) i j =
      if j = a then X i b * 2 else if j = b then X i a * 2 else X i j := by
  have hs : (wittGram a b)ᵀ = wittGram a b := by
    ext k l
    by_cases hka : k = a <;> by_cases hkb : k = b <;>
      by_cases hla : l = a <;> by_cases hlb : l = b <;> simp_all [wittGram, eq_comm]
  have h := wittGram_mul (a := a) (b := b) Xᵀ j i
  rw [← hs, ← Matrix.transpose_mul] at h
  simpa only [Matrix.transpose_apply, mul_comm (2 : ℂ)] using h

/-- The horizontal coordinates give the middle entries of the last column.
The last central coordinate gives the imaginary part of its first entry. -/
def wittPositiveMatrix (a b : ι) (w : Middle a b → ℂ) (u : ℝ) : Mat :=
  Matrix.of fun i j =>
    if i = a then
      if hj : j ≠ a ∧ j ≠ b then -star (w ⟨j, hj⟩) / 2
      else if j = b then Complex.I * (u : ℂ) else 0
    else if hj : i ≠ a ∧ i ≠ b then
      if j = b then w ⟨i, hj⟩ else 0
    else 0

omit [Fintype ι] in
theorem wittPositiveMatrix_apply_middle_right (w : Middle a b → ℂ) (u : ℝ) (i : Middle a b) :
    wittPositiveMatrix a b w u i b = w i := by
  simp [wittPositiveMatrix, i.property.1, i.property.2]

omit [Fintype ι] in
theorem wittPositiveMatrix_apply_left_right (w : Middle a b → ℂ) (u : ℝ) :
    wittPositiveMatrix a b w u a b = Complex.I * (u : ℂ) := by
  simp [wittPositiveMatrix]

include hab in
theorem wittPositiveMatrix_mem_positive (w : Middle a b → ℂ) (u : ℝ) :
    wittPositiveMatrix a b w u ∈ positive a b := by
  refine mem_positive.mpr fun i j hij => ?_
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all [wittPositiveMatrix, weight, Ne.symm hab]

include hab in
theorem wittPositiveMatrix_skew (w : Middle a b → ℂ) (u : ℝ) :
    let X := wittPositiveMatrix a b w u
    Xᴴ * wittGram a b + wittGram a b * X = 0 := by
  ext i j
  rw [Matrix.add_apply, mul_wittGram, wittGram_mul, Matrix.zero_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all [wittPositiveMatrix, Ne.symm hab, star_div₀, star_mul, Complex.conj_I] <;> ring

include hab in
theorem eq_wittPositiveMatrix_of_mem_of_skew {X : Mat} (hp : X ∈ positive a b)
    (hs : Xᴴ * wittGram a b + wittGram a b * X = 0) :
    X = wittPositiveMatrix a b (fun i => X i b) (X a b).im := by
  have hEq (i j : ι) :=
    congrArg (fun T : Mat => T i j) hs
  simp only [Matrix.add_apply, mul_wittGram, wittGram_mul, Matrix.zero_apply,
    Matrix.conjTranspose_apply] at hEq
  have hr : (X a b).re = 0 := by
    have h := hEq b b
    simp only [hab.symm, ite_false, ite_true] at h
    have hre := congrArg Complex.re h
    simp [Complex.mul_re] at hre
    linarith
  have hcentral : X a b = Complex.I * ((X a b).im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hr]
  have hrow (i : Middle a b) : X a i = -star (X i b) / 2 := by
    have h := congrArg star (hEq (i : ι) b)
    simp only [i.property.1, i.property.2, hab.symm, ite_false, ite_true, star_add, star_mul,
      star_star, star_zero, star_ofNat] at h
    linear_combination h / 2
  ext i j
  by_cases hia : i = a
  · subst i
    by_cases hja : j = a
    · subst j
      simpa [wittPositiveMatrix, hab] using mem_positive.mp hp a a le_rfl
    by_cases hjb : j = b
    · subst j
      simpa only [wittPositiveMatrix_apply_left_right] using hcentral
    simpa [wittPositiveMatrix, hja, hjb] using hrow ⟨j, hja, hjb⟩
  by_cases hib : i = b
  · subst i
    have hz := mem_positive.mp hp b j ((weight_right hab).trans_le (neg_one_le_weight a b j))
    simpa [wittPositiveMatrix, hab.symm] using hz
  by_cases hjb : j = b
  · subst j
    simp [wittPositiveMatrix, hia, hib]
  have hz := mem_positive.mp hp i j (by
    rw [show weight a b i = 0 by simp [weight, hia, hib]]
    exact zero_le_weight hjb)
  simpa [wittPositiveMatrix, hia, hib, hjb] using hz

include hab in
/-- The first-to-last entry of the positive exponential is the imaginary
coordinate minus one quarter of the squared horizontal norm. -/
theorem wittPositiveMatrix_exp_apply_left_right (w : Middle a b → ℂ) (u : ℝ) :
    let X := wittPositiveMatrix a b w u
    (1 + X + (1 / 2 : ℝ) • X ^ 2 : Mat) a b =
      Complex.I * (u : ℂ) - ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) / 4 := by
  dsimp only
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.one_apply_ne hab, zero_add,
    wittPositiveMatrix_apply_left_right, Matrix.smul_apply, Complex.real_smul, pow_two,
    Matrix.mul_apply]
  let f (i : ι) := wittPositiveMatrix a b w u a i * wittPositiveMatrix a b w u i b
  have hf :
      ∑ i, f i = ∑ i : Middle a b, -((Complex.normSq (w i) : ℝ) : ℂ) / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ≠ a ∧ i ≠ b) f,
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i => ¬(i ≠ a ∧ i ≠ b)), f i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases not_and_or.mp (Finset.mem_filter.mp hi).2 with h | h
      · rcases not_not.mp h with rfl
        simp [f, wittPositiveMatrix, hab]
      · rcases not_not.mp h with rfl
        simp [f, wittPositiveMatrix, hab.symm]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    change wittPositiveMatrix a b w u a i * wittPositiveMatrix a b w u i b = _
    rw [wittPositiveMatrix_apply_middle_right]
    rw [show wittPositiveMatrix a b w u a i = -star (w i) / 2 by simp [wittPositiveMatrix, i.property]]
    rw [Complex.star_def, neg_div, neg_mul, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (w i)),
      Complex.mul_conj, ← neg_div]
  change Complex.I * (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * (∑ i, f i) = _
  rw [hf]
  simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, Complex.ofReal_sum,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

end Langlands.Algebra.RankOneMatrix
