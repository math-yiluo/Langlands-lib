import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A frame of the real Lie model invariant under the compact subgroup

The real Frobenius form `B(X, Y) = Re ∑_i tr(X_iᴴ Y_i)` on `∏_i M_n(ℂ)` has the orthonormal
basis `E^i_{ab}`, `√-1 E^i_{ab}`, and it is invariant under conjugation by unitary
matrices. The projections `½ (f - σ f)` of these basis vectors to the real Lie model of the
norm-one group form a spanning family `harrisLieFrame` whose "sum of squares"
`∑_k X_k ⊗ X_k` is invariant under conjugation by elements of the norm-one group that are
unitary. See `HarrisUnitaryFrobeniusFrame.md`.
-/

noncomputable section

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Shimura

section Contraction

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) (f : ι → M)
  (hf : ∀ x, ∑ k, B x (f k) • f k = x)

include hB hf in
private theorem sum_mul_eq_of_isometry (A A' : M →ₗ[ℝ] M) (hAA' : ∀ x, A (A' x) = x)
    (hA : ∀ x y, B (A x) (A y) = B x y) (l m : ι) :
    ∑ k, B (A (f k)) (f l) * B (A (f k)) (f m) = B (f l) (f m) := by
  have h1 (k : ι) (x : M) : B (A (f k)) x = B (A' x) (f k) := by
    have h := hA (f k) (A' x)
    rw [hAA'] at h
    rw [h, hB]
  have h2 (x y : M) : B (A' x) (A' y) = B x y := by
    have h := hA (A' x) (A' y)
    rw [hAA', hAA'] at h
    exact h.symm
  simp_rw [h1]
  have h3 : B (A' (f m)) (∑ k, B (A' (f l)) (f k) • f k) =
      ∑ k, B (A' (f l)) (f k) * B (A' (f m)) (f k) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [← h3, hf, h2, hB]

include hB hf in
private theorem sum_bilinear_of_isometry_aux (β : M →ₗ[ℝ] M →ₗ[ℝ] N) (A A' : M →ₗ[ℝ] M)
    (hAA' : ∀ x, A (A' x) = x) (hA : ∀ x y, B (A x) (A y) = B x y) :
    ∑ k, β (A (f k)) (A (f k)) = ∑ l, ∑ m, B (f l) (f m) • β (f l) (f m) := by
  have hexp (k : ι) : β (A (f k)) (A (f k)) =
      ∑ l, ∑ m, (B (A (f k)) (f l) * B (A (f k)) (f m)) • β (f l) (f m) := by
    conv_lhs => rw [← hf (A (f k))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul, sum_mul_eq_of_isometry B hB f hf A A' hAA' hA l m]

include hB hf in
/-- **Invariance of a contraction.** If `f` is a reproducing family for a symmetric form `B`
(`∑_k B(x, f_k) f_k = x`) and `A` is an invertible isometry of `B`, then for every bilinear
map `β`, `∑_k β(A f_k, A f_k) = ∑_k β(f_k, f_k)`. Both sides equal
`∑_{l,m} B(f_l, f_m) β(f_l, f_m)`. -/
theorem sum_bilinear_comp_isometry (β : M →ₗ[ℝ] M →ₗ[ℝ] N) (A A' : M →ₗ[ℝ] M)
    (hAA' : ∀ x, A (A' x) = x) (hA : ∀ x y, B (A x) (A y) = B x y) :
    ∑ k, β (A (f k)) (A (f k)) = ∑ k, β (f k) (f k) := by
  rw [sum_bilinear_of_isometry_aux B hB f hf β A A' hAA' hA,
    ← sum_bilinear_of_isometry_aux B hB f hf β LinearMap.id LinearMap.id (fun _ => rfl)
      (fun _ _ => rfl)]
  rfl

end Contraction

section Frobenius

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)

variable (n I) in
/-- The real Frobenius form `B(X, Y) = Re ∑_i tr(X_iᴴ Y_i)` on `∏_i M_n(ℂ)`. -/
def harrisFrobeniusForm : M →ₗ[ℝ] M →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => (∑ i, Matrix.trace ((star X * Y) i)).re)
    (fun X X' Y => by
      simp [star_add, add_mul, Matrix.trace_add, Finset.sum_add_distrib])
    (fun r X Y => by
      simp [star_smul, Matrix.trace_smul, Finset.mul_sum])
    (fun X Y Y' => by
      simp [mul_add, Matrix.trace_add, Finset.sum_add_distrib])
    (fun r X Y => by
      simp [Matrix.trace_smul, Finset.mul_sum])

omit [DecidableEq I] in
theorem harrisFrobeniusForm_apply (X Y : M) :
    harrisFrobeniusForm n I X Y = (∑ i, Matrix.trace ((star X * Y) i)).re :=
  rfl

omit [DecidableEq I] in
theorem harrisFrobeniusForm_comm (X Y : M) :
    harrisFrobeniusForm n I X Y = harrisFrobeniusForm n I Y X := by
  simp only [harrisFrobeniusForm_apply]
  rw [← Complex.conj_re, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply, Pi.star_apply, Matrix.star_eq_conjTranspose]
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

omit [DecidableEq I] in
/-- Conjugation by a unitary element preserves the Frobenius form. -/
theorem harrisFrobeniusForm_conj {u w : M} (huw : u * w = 1) (hstar : star u = w) (X Y : M) :
    harrisFrobeniusForm n I (w * X * u) (w * Y * u) = harrisFrobeniusForm n I X Y := by
  have hsw : star w = u := by rw [← hstar, star_star]
  have e : star (w * X * u) * (w * Y * u) = w * (star X * Y) * u := by
    rw [star_mul, star_mul, hstar, hsw]
    calc w * (star X * u) * (w * Y * u) = w * star X * (u * w) * Y * u := by
          simp only [mul_assoc]
      _ = w * (star X * Y) * u := by rw [huw, mul_one, mul_assoc w]
  simp only [harrisFrobeniusForm_apply]
  rw [e]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply]
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Pi.mul_apply u w i, huw, Pi.one_apply, one_mul]

theorem harrisFrobeniusForm_single (W : M) (i : I) (a b : Fin n) (c : ℂ) :
    harrisFrobeniusForm n I W (Pi.single i (Matrix.single a b c)) = (star (W i a b) * c).re := by
  rw [harrisFrobeniusForm_apply, Finset.sum_eq_single i]
  · simp [Matrix.trace_mul_single, Matrix.star_apply]
  · intro j _ hj
    simp [hj]
  · simp

variable (n I) in
/-- The real basis `E^i_{ab}` (`false`) and `√-1 E^i_{ab}` (`true`) of `∏_i M_n(ℂ)`. -/
def harrisFrobeniusBasis (k : I × Fin n × Fin n × Bool) : M :=
  Pi.single k.1 (Matrix.single k.2.1 k.2.2.1 (if k.2.2.2 then Complex.I else 1))

omit [Fintype I] in
private theorem single_re_add_im (i : I) (a b : Fin n) (z : ℂ) :
    (star z * Complex.I).re • (Pi.single i (Matrix.single a b Complex.I) : M) +
      (star z * 1).re • (Pi.single i (Matrix.single a b 1) : M) =
      (Pi.single i (Matrix.single a b z) : M) := by
  rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add, Matrix.smul_single,
    Matrix.smul_single, ← Matrix.single_add]
  congr 2
  apply Complex.ext <;> simp

/-- The basis `harrisFrobeniusBasis` is orthonormal for the Frobenius form: every `W` is
`∑_k B(W, f_k) f_k`. -/
theorem sum_harrisFrobeniusForm_basis (W : M) :
    ∑ k, harrisFrobeniusForm n I W (harrisFrobeniusBasis n I k) • harrisFrobeniusBasis n I k =
      W := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, harrisFrobeniusBasis, ↓reduceIte,
    Bool.false_eq_true, harrisFrobeniusForm_single, single_re_add_im]
  conv_rhs => rw [← Finset.univ_sum_single W]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Matrix.matrix_eq_sum_single (W i)]
  ext j : 1
  simp only [Finset.sum_apply]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

end Frobenius

section LieFrame

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "S" => HarrisUnitaryLieModel n I d
local notation "σ" => harrisArchimedeanInvolution n I d

omit [Fintype I] in
private theorem involution_sub (X Y : M) : σ (X - Y) = σ X - σ Y :=
  map_sub (σ).linear X Y

omit [Fintype I] in
private theorem half_sub_skew (W : M) :
    σ ((1 / 2 : ℝ) • (W - σ W)) = -((1 / 2 : ℝ) • (W - σ W)) := by
  rw [(σ).apply_smul, involution_sub, (σ).apply_apply, ← smul_neg, neg_sub]

variable (n I d) in
/-- The projection `W ↦ ½ (W - σ W)` of `∏_i M_n(ℂ)` onto the real Lie model. -/
def harrisLieProj : M →ₗ[ℝ] S where
  toFun W := ⟨(1 / 2 : ℝ) • (W - σ W), mem_harrisUnitaryLieModel_iff.mpr (half_sub_skew W)⟩
  map_add' W W' := by
    ext1
    simp only [Submodule.coe_add, (σ).apply_add]
    rw [← smul_add]
    congr 1
    abel
  map_smul' r W := by
    ext1
    simp only [Submodule.coe_smul, (σ).apply_smul, RingHom.id_apply, smul_sub, smul_comm r]

theorem harrisLieProj_apply (W : M) :
    (harrisLieProj n I d W : M) = (1 / 2 : ℝ) • (W - σ W) :=
  rfl

/-- The projection restricts to the identity on the Lie model. -/
theorem harrisLieProj_coe (X : S) : harrisLieProj n I d (X : M) = X := by
  ext1
  rw [harrisLieProj_apply, mem_harrisUnitaryLieModel_iff.mp X.2, sub_neg_eq_add, smul_add,
    ← add_smul]
  norm_num

omit [Fintype I] in
private theorem involution_conj {u w : M} (hσ : σ u = w) (W : M) :
    σ (w * W * u) = w * σ W * u := by
  have hw : σ w = u := by rw [← hσ, (σ).apply_apply]
  rw [(σ).apply_mul, (σ).apply_mul, hσ, hw, mul_assoc]

/-- The projection commutes with conjugation `W ↦ w W u` whenever `σ u = w`. -/
theorem harrisLieProj_conj {u w : M} (hσ : σ u = w) (W : M) :
    (harrisLieProj n I d (w * W * u) : M) = w * (harrisLieProj n I d W : M) * u := by
  rw [harrisLieProj_apply, harrisLieProj_apply, involution_conj hσ, ← sub_mul, ← mul_sub,
    mul_smul_comm, smul_mul_assoc]

theorem conj_mem_harrisUnitaryLieModel {u w : M} (hσ : σ u = w) (X : S) :
    w * (X : M) * u ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M) := by
  rw [← harrisLieProj_coe X, ← harrisLieProj_conj hσ]
  exact (harrisLieProj n I d _).2

variable (n I d) in
/-- Conjugation `X ↦ w X u` of the real Lie model, for `σ u = w`. -/
def harrisLieConj {u w : M} (hσ : σ u = w) : S →ₗ[ℝ] S where
  toFun X := ⟨w * (X : M) * u, conj_mem_harrisUnitaryLieModel hσ X⟩
  map_add' X Y := by
    ext1
    simp only [Submodule.coe_add, mul_add, add_mul]
  map_smul' r X := by
    ext1
    simp only [Submodule.coe_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

theorem harrisLieConj_apply {u w : M} (hσ : σ u = w) (X : S) :
    (harrisLieConj n I d hσ X : M) = w * (X : M) * u :=
  rfl

variable (n I d) in
/-- The spanning family `½ (f_k - σ f_k)` of the real Lie model, indexed like the Frobenius
basis `f_k`. -/
def harrisLieFrame (k : I × Fin n × Fin n × Bool) : S :=
  harrisLieProj n I d (harrisFrobeniusBasis n I k)

/-- The family `harrisLieFrame` spans the real Lie model. -/
theorem span_harrisLieFrame :
    Submodule.span ℝ (Set.range (harrisLieFrame n I d)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun X => ?_
  have h : X = ∑ k, harrisFrobeniusForm n I (X : M) (harrisFrobeniusBasis n I k) •
      harrisLieFrame n I d k := by
    conv_lhs => rw [← harrisLieProj_coe X, ← sum_harrisFrobeniusForm_basis (X : M)]
    rw [map_sum]
    simp only [map_smul, harrisLieFrame]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **The sum of squares of the frame is invariant under unitary conjugation.** For `u` unitary
with `σ u = u⁻¹ = w`, and every bilinear map `β` on the Lie model,
`∑_k β(w X_k u, w X_k u) = ∑_k β(X_k, X_k)`. -/
theorem sum_harrisLieFrame_conj {N : Type*} [AddCommGroup N] [Module ℝ N] {u w : M}
    (huw : u * w = 1) (hwu : w * u = 1) (hstar : star u = w) (hσ : σ u = w)
    (β : S →ₗ[ℝ] S →ₗ[ℝ] N) :
    ∑ k, β (harrisLieConj n I d hσ (harrisLieFrame n I d k))
        (harrisLieConj n I d hσ (harrisLieFrame n I d k)) =
      ∑ k, β (harrisLieFrame n I d k) (harrisLieFrame n I d k) := by
  let A : M →ₗ[ℝ] M := (LinearMap.mulLeft ℝ w).comp (LinearMap.mulRight ℝ u)
  let A' : M →ₗ[ℝ] M := (LinearMap.mulLeft ℝ u).comp (LinearMap.mulRight ℝ w)
  have hA (W : M) : A W = w * W * u := (mul_assoc w W u).symm
  have hAA' (W : M) : A (A' W) = W := by
    simp only [A, A', LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [show w * (u * (W * w) * u) = (w * u) * W * (w * u) by simp only [mul_assoc], hwu,
      one_mul, mul_one]
  have hB (W W' : M) : harrisFrobeniusForm n I (A W) (A W') = harrisFrobeniusForm n I W W' := by
    rw [hA, hA]
    exact harrisFrobeniusForm_conj huw hstar W W'
  have hconj (W : M) : harrisLieConj n I d hσ (harrisLieProj n I d W) =
      harrisLieProj n I d (A W) := by
    ext1
    rw [harrisLieConj_apply, hA, harrisLieProj_conj hσ]
  have h := sum_bilinear_comp_isometry (harrisFrobeniusForm n I) harrisFrobeniusForm_comm
    (harrisFrobeniusBasis n I) sum_harrisFrobeniusForm_basis
    (β.compl₁₂ (harrisLieProj n I d) (harrisLieProj n I d)) A A' hAA' hB
  simp only [LinearMap.compl₁₂_apply] at h
  simp only [harrisLieFrame, hconj]
  exact h

end LieFrame

end Langlands.Shimura
