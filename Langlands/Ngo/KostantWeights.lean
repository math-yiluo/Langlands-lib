import Langlands.Ngo.ToralJacobian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Langlands.CommutativeAlgebra.FormallySmoothLocalCompletion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Positive weights and inversion of polynomial maps -/

noncomputable section
open MvPolynomial
namespace Langlands.Ngo.Kostant

variable {k σ ι : Type*} [Field k]

private lemma eq_zero_of_weight_zero (w : σ → ℕ) (hw : ∀ j, 0 < w j)
    {m : σ →₀ ℕ} (hm : m.weight w = 0) : m = 0 := by
  ext i
  exact Nat.eq_zero_of_le_zero ((Finsupp.le_weight w (hw i).ne' m).trans hm.le)

private lemma partial_eq_zero {w : σ → ℕ} {p : MvPolynomial σ k} {d : ℕ}
    (hp : IsWeightedHomogeneous w p d) {j : σ} (hj : d < w j) : pderiv j p = 0 := by
  ext m
  rw [coeff_pderiv, hp.coeff_eq_zero _ (by rw [map_add, Finsupp.weight_single, one_smul]; omega)]
  simp

private lemma partial_eq_const {w : σ → ℕ} (hw : ∀ j, 0 < w j) {p : MvPolynomial σ k}
    {d : ℕ} (hp : IsWeightedHomogeneous w p d) {j : σ} (hj : w j = d) :
    pderiv j p = C (p.coeff (Finsupp.single j 1)) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm, coeff_pderiv]
  rw [coeff_C, ite_eq_right (Ne.symm hm), (hp.pderiv (show 0 + w j = d by simpa using hj)).coeff_eq_zero]
  exact fun h => hm (eq_zero_of_weight_zero w hw h)

variable [Fintype ι] [DecidableEq ι]

/-- A square minor whose column weights exhaust the row degrees is constant. -/
theorem det_partials {w : σ → ℕ} (hw : ∀ j, 0 < w j) {p : ι → MvPolynomial σ k}
    {d : ι → ℕ} (hp : ∀ i, IsWeightedHomogeneous w (p i) (d i)) (e : ι → σ)
    (hsum : (∑ i, d i) = ∑ j, w (e j)) :
    (Matrix.of fun i j => pderiv (e j) (p i)).det =
      C (Matrix.of fun i j => (p i).coeff (Finsupp.single (e j) 1)).det := by
  rw [RingHom.map_det, Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => congrArg (Equiv.Perm.sign τ • ·) ?_
  simp only [Matrix.of_apply]
  by_cases h : ∀ j, w (e j) ≤ d (τ j)
  · have he := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun j => w (e j)) (g := fun j => d (τ j)) (fun j _ => h j)).mp
      (hsum.symm.trans (Equiv.sum_comp τ d).symm)
    exact Finset.prod_congr rfl fun i hi => partial_eq_const hw (hp _) (he i hi)
  push Not at h
  obtain ⟨j, hj⟩ := h
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (partial_eq_zero (hp _) hj),
    Finset.prod_eq_zero (Finset.mem_univ j)]
  change C ((p (τ j)).coeff (Finsupp.single (e j) 1)) = (0 : MvPolynomial σ k)
  rw [(hp _).coeff_eq_zero, map_zero]
  simpa [Finsupp.weight_single] using hj.ne'

omit [Fintype ι] [DecidableEq ι] in
private lemma mem_of_linear_vanish {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    (S : Subalgebra k (MvPolynomial ι k)) {m : ℕ} (ih : ∀ j, w j < m → X j ∈ S)
    {p : MvPolynomial ι k} (hp : IsWeightedHomogeneous w p m)
    (hl : ∀ j, p.coeff (Finsupp.single j 1) = 0) : p ∈ S := by
  rw [p.as_sum]
  refine S.sum_mem fun a ha => ?_
  rw [monomial_eq]
  refine S.mul_mem (S.algebraMap_mem _) (S.prod_mem fun i hi => S.pow_mem (ih i ?_) _)
  have hne := Finsupp.mem_support_iff.mp hi
  have h := Finsupp.weight_sub_single_add (w := w) hne
  rw [hp (mem_support_iff.mp ha)] at h
  by_contra! hle
  have he := eq_zero_of_weight_zero w hw (m := a - Finsupp.single i 1) (by omega)
  have hsing := Finsupp.sub_add_single_one_cancel hne
  rw [he, zero_add] at hsing
  exact mem_support_iff.mp ha (hsing ▸ hl i)

/-- In positive weights a polynomial change of variables with invertible linear
part can be inverted one weight at a time. -/
theorem weighted_bijective {w d : ι → ℕ} (hw : ∀ j, 0 < w j) (p : ι → MvPolynomial ι k)
    (hp : ∀ i, IsWeightedHomogeneous w (p i) (d i))
    (hl : (Matrix.of fun i j => (p i).coeff (Finsupp.single j 1)).det ≠ 0) :
    Function.Bijective (aeval (R := k) p) := by
  let M := Matrix.of fun i j => (p i).coeff (Finsupp.single j 1)
  let S := (aeval (R := k) p).range
  have hinv := M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hl)
  have hX (m : ℕ) : ∀ j, w j = m → X j ∈ S := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj
      let y : ι → k := fun i => if d i = m then M⁻¹ j i else 0
      let q := ∑ i, C (y i) * p i
      have hq : q ∈ S := by
        refine S.sum_mem fun i _ => S.mul_mem (S.algebraMap_mem _) ?_
        exact ⟨X i, aeval_X _ _⟩
      have hqm : IsWeightedHomogeneous w q m := by
        apply IsWeightedHomogeneous.sum
        intro i _
        by_cases h : d i = m
        · exact h ▸ (hp i).C_mul (y i)
        · simp [y, h, isWeightedHomogeneous_zero]
      have hr : X j - q ∈ S := by
        apply mem_of_linear_vanish hw S (fun l h => ih _ h l rfl)
          ((hj ▸ isWeightedHomogeneous_X k w j : IsWeightedHomogeneous w (X j) m).sub hqm)
        intro l
        rw [coeff_sub, sub_eq_zero]
        by_cases h : w l = m
        · have hM := congrArg (fun N : Matrix ι ι k => N j l) hinv
          change (M⁻¹ * M) j l = (1 : Matrix ι ι k) j l at hM
          rw [Matrix.mul_apply, Matrix.one_apply] at hM
          simp only [coeff_X, (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0)).eq_iff]
          unfold q
          rw [← hM, coeff_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_C_mul]
          by_cases he : d i = m
          · simp [y, he, M]
          · have hm : M i l = 0 := (hp i).coeff_eq_zero _ (by simpa [Finsupp.weight_single, h] using Ne.symm he)
            simp [hm, y, he]
        · rw [(hj ▸ isWeightedHomogeneous_X k w j : IsWeightedHomogeneous w (X j) m).coeff_eq_zero,
            hqm.coeff_eq_zero] <;> simpa [Finsupp.weight_single] using h
      exact (sub_add_cancel (X j) q) ▸ S.add_mem hr hq
  have hs : Function.Surjective (aeval (R := k) p) := by
    intro a
    change a ∈ S
    induction a using MvPolynomial.induction_on with
    | C c => exact S.algebraMap_mem c
    | add _ _ ha hb => exact S.add_mem ha hb
    | mul_X _ i ha => exact S.mul_mem ha (hX _ i rfl)
  exact ⟨Langlands.CommutativeAlgebra.FormallySmoothLocalCompletion.injective_of_surjective_endo
    (aeval (R := k) p).toRingHom hs, hs⟩

/-- The Jacobian of homogeneous polynomials has the expected ordinary degree. -/
theorem jacobian_homogeneous {n : ℕ} {p : Fin n → MvPolynomial (Fin n) k}
    {d : Fin n → ℕ} (h : ∀ i, (p i).IsHomogeneous (d i)) :
    IsHomogeneous (polynomialJacobian p) (∑ i, (d i - 1)) := by
  rw [polynomialJacobian, Matrix.det_apply]
  apply IsHomogeneous.sum
  intro τ _
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul k]
  apply (homogeneousSubmodule _ _ _).smul_mem
  have hm := IsHomogeneous.prod Finset.univ (fun i => pderiv i (p (τ i)))
    (fun i => d (τ i) - 1) (fun i _ => (h (τ i)).pderiv)
  rw [Equiv.sum_comp τ (fun i => d i - 1)] at hm
  exact hm

lemma scale_monomial {A : Type*} [CommRing A] [Algebra k A] (w : σ → ℕ)
    (x : σ → A) (z : A) (m : σ →₀ ℕ) (c : k) :
    aeval (fun i => z ^ w i * x i) (monomial m c) =
      z ^ (m.weight w) * aeval x (monomial m c) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  simp only [Finset.prod_pow_eq_pow_sum, mul_comm (w _)]
  ring

lemma homogeneous_scale {A : Type*} [CommRing A] [Algebra k A] {w : σ → ℕ}
    {d : ℕ} {p : MvPolynomial σ k} (hp : IsWeightedHomogeneous w p d) (x : σ → A) (z : A) :
    aeval (fun i => z ^ w i * x i) p = z ^ d * aeval x p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm => (scale_monomial w x z m (p.coeff m)).trans
    (by rw [hp (mem_support_iff.mp hm)])

lemma weighted_of_scale (w : σ → ℕ) {d : ℕ} {p : MvPolynomial σ k} {s : ℕ} (hs : 0 < s)
    (he : aeval (fun i => (Polynomial.X ^ s) ^ w i * Polynomial.C (X i : MvPolynomial σ k)) p =
      (Polynomial.X ^ s) ^ d * Polynomial.C p) : IsWeightedHomogeneous w p d := by
  let x := fun i => Polynomial.C (X i : MvPolynomial σ k)
  have hx (q : MvPolynomial σ k) : aeval x q = Polynomial.C q := by
    have hc : aeval (R := k) x = (Polynomial.CAlgHom (R := k) (A := MvPolynomial σ k)) := by
      ext i
      simp [x]
    rw [hc]
    rfl
  have h (q : MvPolynomial σ k) :
      (aeval (fun i => (Polynomial.X ^ s) ^ w i * x i) q).coeff (s * d) =
        weightedHomogeneousComponent w d q := by
    induction q using MvPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, Polynomial.coeff_add, ha, hb, map_add]
    | monomial m c =>
      rw [scale_monomial, hx, ← pow_mul, mul_comm, Polynomial.coeff_C_mul_X_pow,
        weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w m c rfl)]
      simp [hs.ne']
  have hh := h p
  unfold x at hh
  rw [he, ← pow_mul, mul_comm, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hh
  exact hh.symm ▸ weightedHomogeneousComponent_isWeightedHomogeneous (w := w) d p


omit [Fintype ι] in
/-- Setting the auxiliary variables to zero commutes with partial derivatives
in the retained variables. -/
lemma partial_specialize (r : MvPolynomial (ι ⊕ ι) k →ₐ[k] MvPolynomial ι k)
    (hl : ∀ i, r (X (.inl i)) = X i) (hr : ∀ i, r (X (.inr i)) = 0)
    (j : ι) (q : MvPolynomial (ι ⊕ ι) k) :
    pderiv j (r q) = r (pderiv (.inl j) q) := by
  classical
  have h (i : ι ⊕ ι) : pderiv j (r (X i)) = r (pderiv (.inl j) (X i)) := by
    cases i with
    | inl i => simp [hl, pderiv_X, Pi.single_apply, apply_ite r]
    | inr i => simp [hr, pderiv_X]
  induction q using MvPolynomial.induction_on with
  | C c => rw [show r (C c) = C c from r.commutes c, pderiv_C, pderiv_C, map_zero]
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, Derivation.leibniz, smul_eq_mul, ha, h, map_add]

/-- Nonvanishing can be tested after making an arbitrary specialization in
all variables, even though the resulting isomorphism uses only the left ones. -/
theorem bijective_of_partial_det {A : Type*} [CommRing A] [Algebra k A]
    {w d : ι → ℕ} (hw : ∀ j, 0 < w j) (q : ι → MvPolynomial (ι ⊕ ι) k)
    (hq : ∀ i, IsWeightedHomogeneous (Sum.elim w (fun _ => 1)) (q i) (d i))
    (hsum : (∑ i, d i) = ∑ j, w j)
    (f : MvPolynomial (ι ⊕ ι) k →ₐ[k] A)
    (h : (Matrix.of fun i j => f (pderiv (.inl j) (q i))).det ≠ 0)
    (r : MvPolynomial (ι ⊕ ι) k →ₐ[k] MvPolynomial ι k)
    (hl : ∀ i, r (X (.inl i)) = X i) (hr : ∀ i, r (X (.inr i)) = 0)
    (hp : ∀ i, IsWeightedHomogeneous w (r (q i)) (d i)) :
    Function.Bijective (aeval (R := k) (fun i => r (q i))) := by
  have hW : ∀ j, 0 < Sum.elim w (fun _ : ι => 1) j := by
    rintro (j | j)
    · exact hw j
    · exact Nat.zero_lt_one
  have hdet := det_partials hW hq Sum.inl hsum
  have hdet' := det_partials hw hp id hsum
  apply weighted_bijective hw _ hp
  intro he
  simp only [id_eq, he, map_zero] at hdet'
  let M := Matrix.of fun i j => pderiv (Sum.inl j) (q i)
  have hz : r M.det = 0 := by
    rw [AlgHom.map_det]
    convert hdet' using 2
    ext i j : 1
    exact (partial_specialize r hl hr j (q i)).symm
  unfold M at hz
  rw [hdet, show ∀ x, r (C x) = C x from fun x => r.commutes x] at hz
  have h0 := congrArg MvPolynomial.constantCoeff hz
  rw [constantCoeff_C, map_zero] at h0
  apply h
  change (f.mapMatrix M).det = 0
  rw [← AlgHom.map_det, show M.det = _ from hdet, h0, map_zero, map_zero]

end Langlands.Ngo.Kostant
