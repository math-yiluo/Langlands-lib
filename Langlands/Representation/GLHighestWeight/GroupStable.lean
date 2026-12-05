import Langlands.Representation.GLHighestWeight.LieIrreducible
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Stability of the Lie span under right translation

The Lie span `lieSpan ℚ e` is stable under the right translation `subst g` by every family `g`
of rational matrices (`subst_mem_lieSpan`). For an elementary matrix `1 + s E^{(i)}_{ab}` this
follows from a differential equation in `s` (`curve_derivative`); every matrix is a product of
transvections and a diagonal matrix (`Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`).
-/

noncomputable section

open MvPolynomial

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (e : I → Fin n → ℕ)

section Curve

variable (i : I) (a b : Fin n)

/-- Right translation by `1 + T E^{(i)}_{ab}`, with values in polynomials in `T`. -/
def curve : MvPolynomial (Var I n) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (Var I n) ℚ) :=
  aeval fun v => Polynomial.C (X v) +
    if v.1 = i ∧ v.2.2 = b then Polynomial.X * Polynomial.C (X (v.1, v.2.1, a)) else 0

omit [Fintype I] in
theorem curve_X (j : I) (r c : Fin n) :
    curve i a b (X (j, r, c)) = Polynomial.C (X (j, r, c)) +
      if j = i ∧ c = b then Polynomial.X * Polynomial.C (X (j, r, a)) else 0 :=
  aeval_X _ _

omit [Fintype I] in
/-- The differential equation `(1 + δ T) d/dT R_T(p) = R_T(D_E p)`, `δ = [a = b]`. -/
theorem curve_derivative (p : MvPolynomial (Var I n) ℚ) :
    (1 + (if a = b then 1 else 0) * Polynomial.X) * Polynomial.derivative (curve i a b p) =
      curve i a b (der (unit i a b) p) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    have : curve i a b (C q) = Polynomial.C (C q) := by
      simp [curve, algebraMap_eq, Polynomial.algebraMap_apply]
    simp [this]
  | add p q hp hq => rw [map_add, map_add, mul_add, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    obtain ⟨j, r, c⟩ := v
    have hv : (1 + (if a = b then 1 else 0) * Polynomial.X) *
        Polynomial.derivative (curve i a b (X (j, r, c))) =
        curve i a b (der (unit i a b) (X (j, r, c))) := by
      rw [curve_X, der_unit_X]
      by_cases h : j = i ∧ c = b
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, ↓reduceIte, map_add, Polynomial.derivative_C, zero_add,
          Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, mul_zero, add_zero,
          curve_X, true_and]
        by_cases hab : a = c
        · subst hab; simp; ring
        · simp [hab]
      · simp [h]
    rw [map_mul, Polynomial.derivative_mul, Derivation.leibniz, map_add, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, ← hp, ← hv]
    ring

omit [Fintype I] in
theorem curve_coeff_zero (p : MvPolynomial (Var I n) ℚ) : (curve i a b p).coeff 0 = p := by
  have h : (Polynomial.constantCoeff).comp (curve i a b).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [curve, algebraMap_eq, Polynomial.algebraMap_apply]
    · rintro ⟨j, r, c⟩
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, curve_X,
        RingHom.id_apply]
      split_ifs <;> simp
  have := congrArg (fun φ => φ p) h
  simpa [Polynomial.coeff_zero_eq_eval_zero] using this

omit [Fintype I] in
theorem curve_coeff_succ (p : MvPolynomial (Var I n) ℚ) (k : ℕ) :
    (curve i a b p).coeff (k + 1) * (k + 1) + (if a = b then 1 else 0) * k *
      (curve i a b p).coeff k = (curve i a b (der (unit i a b) p)).coeff k := by
  have h := congrArg (fun q => Polynomial.coeff q k) (curve_derivative i a b p)
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte, one_mul, add_mul, Polynomial.coeff_add] at h ⊢
    rw [← h, Polynomial.coeff_derivative]
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  · simp only [hab, ↓reduceIte, zero_mul, add_zero, one_mul] at h ⊢
    rw [← h, Polynomial.coeff_derivative]

/-- The coefficients of the curve through an element of the Lie span stay in the Lie span. -/
theorem curve_coeff_mem (k : ℕ) : ∀ p ∈ lieSpan ℚ e, (curve i a b p).coeff k ∈ lieSpan ℚ e := by
  induction k with
  | zero => intro p hp; rwa [curve_coeff_zero]
  | succ k ih =>
    intro p hp
    have h := curve_coeff_succ i a b p k
    have hk : ((k : MvPolynomial (Var I n) ℚ) + 1) ≠ 0 := by
      rw [show ((k : MvPolynomial (Var I n) ℚ) + 1) = C ((k : ℚ) + 1) by simp]
      exact (C_ne_zero).mpr (by positivity)
    have heq : (curve i a b p).coeff (k + 1) = ((k : ℚ) + 1)⁻¹ •
        ((curve i a b (der (unit i a b) p)).coeff k -
          ((if a = b then 1 else 0) * k : ℚ) • (curve i a b p).coeff k) := by
      rw [← h]
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      have hk' : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ (C_ne_zero.mpr hk')
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hk', C_1, one_mul]
      split_ifs <;> simp <;> ring
    rw [heq]
    refine Submodule.smul_mem _ _ (sub_mem (ih _ (isDerStable_lieSpan ℚ e _ _ hp)) ?_)
    exact Submodule.smul_mem _ _ (ih p hp)

theorem subst_one_add_unit_eq_eval (s : ℚ) (p : MvPolynomial (Var I n) ℚ) :
    subst (1 + s • unit i a b) p = (curve i a b p).eval (C s) := by
  have h : (subst (1 + s • unit i a b)) =
      ((Polynomial.aeval (C s : MvPolynomial (Var I n) ℚ)).restrictScalars ℚ).comp
        (curve i a b) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, r, c⟩
    rw [subst_X, AlgHom.comp_apply, curve_X, AlgHom.restrictScalars_apply, map_add,
      Polynomial.aeval_C]
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, unit, map_add, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single c]
      · simp
      · intro a' _ ha'
        simp [ha']
      · simp
    · by_cases h : j = i ∧ c = b
      · obtain ⟨rfl, rfl⟩ := h
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'
          simp [Ne.symm ha']
        · simp
      · simp only [h, ↓reduceIte, map_zero]
        refine Finset.sum_eq_zero fun a' _ => ?_
        by_cases hj : j = i
        · subst hj
          have hc : c ≠ b := fun hc => h ⟨rfl, hc⟩
          simp [Ne.symm hc]
        · simp [hj]
  rw [h]
  rfl

/-- Right translation by `1 + s E^{(i)}_{ab}` preserves the Lie span. -/
theorem subst_one_add_unit_mem (s : ℚ) {p : MvPolynomial (Var I n) ℚ} (hp : p ∈ lieSpan ℚ e) :
    subst (1 + s • unit i a b) p ∈ lieSpan ℚ e := by
  rw [subst_one_add_unit_eq_eval, Polynomial.eval_eq_sum_range]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← C_pow, mul_comm, ← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (curve_coeff_mem e i a b k p hp)

end Curve

section Generation

/-- Right translation by `g` preserves the Lie span over `ℚ`. -/
def Preserves (g : I → Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ p ∈ lieSpan ℚ e, subst g p ∈ lieSpan ℚ e

variable {e}

omit [DecidableEq I] in
theorem preserves_one : Preserves e 1 := by
  intro p hp
  rw [subst_one]
  exact hp

omit [DecidableEq I] in
theorem Preserves.mul {g h : I → Matrix (Fin n) (Fin n) ℚ} (hg : Preserves e g)
    (hh : Preserves e h) : Preserves e (g * h) := fun p hp => by
  rw [subst_mul_apply]
  exact hg _ (hh p hp)

omit [Fintype I] in
/-- The family equal to `A` at the factor `i` and to `1` at the other factors. -/
def embed (i : I) (A : Matrix (Fin n) (Fin n) ℚ) : I → Matrix (Fin n) (Fin n) ℚ :=
  Function.update (1 : I → Matrix (Fin n) (Fin n) ℚ) i A

omit [Fintype I] in
theorem embed_mul (i : I) (A B : Matrix (Fin n) (Fin n) ℚ) :
    embed i (A * B) = embed i A * embed i B := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [embed]
  · simp [embed, hj]

omit [Fintype I] in
theorem embed_one (i : I) : embed i (1 : Matrix (Fin n) (Fin n) ℚ) = 1 := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [embed]
  · simp [embed, hj]

omit [Fintype I] in
theorem embed_one_add_single (i : I) (a b : Fin n) (s : ℚ) :
    embed i (1 + s • Matrix.single a b 1) = 1 + s • unit i a b := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [embed, unit]
  · simp [embed, unit, hj]

theorem preserves_embed_transvection (i : I) (t : Matrix.TransvectionStruct (Fin n) ℚ) :
    Preserves e (embed i t.toMatrix) := by
  rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
    show Matrix.single t.i t.j t.c = t.c • Matrix.single t.i t.j (1 : ℚ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], embed_one_add_single]
  exact fun p hp => subst_one_add_unit_mem e i t.i t.j t.c hp

theorem preserves_embed_list (i : I) (l : List (Matrix.TransvectionStruct (Fin n) ℚ)) :
    Preserves e (embed i (l.map Matrix.TransvectionStruct.toMatrix).prod) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, embed_one]
    exact preserves_one
  | cons t l ih =>
    rw [List.map_cons, List.prod_cons, embed_mul]
    exact (preserves_embed_transvection i t).mul ih

theorem preserves_embed_diagonal (i : I) (D : Fin n → ℚ) :
    Preserves e (embed i (Matrix.diagonal D)) := by
  classical
  have key : ∀ s : Finset (Fin n),
      Preserves e (embed i (Matrix.diagonal fun c => if c ∈ s then D c else 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, Matrix.diagonal_one, embed_one]
      exact preserves_one
    | insert c s hc ih =>
      have hdiag : (Matrix.diagonal fun c' => if c' ∈ insert c s then D c' else 1) =
          (Matrix.diagonal fun c' => if c' ∈ s then D c' else 1) *
            (1 + (D c - 1) • Matrix.single c c (1 : ℚ)) := by
        ext r q
        rw [Matrix.diagonal_mul]
        by_cases hrq : r = q
        · subst hrq
          by_cases hrc : r = c
          · subst hrc
            simp [hc]
          · simp [hrc, Ne.symm hrc]
        · have : ¬ (c = r ∧ c = q) := fun h => hrq (h.1.symm.trans h.2)
          simp [hrq, this]
      rw [hdiag, embed_mul, embed_one_add_single]
      exact ih.mul fun p hp => subst_one_add_unit_mem e i c c (D c - 1) hp
  simpa using key Finset.univ

theorem preserves_embed (i : I) (h : Matrix (Fin n) (Fin n) ℚ) : Preserves e (embed i h) := by
  obtain ⟨L, L', D, hM⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec h
  rw [hM, embed_mul, embed_mul]
  exact ((preserves_embed_list i L).mul (preserves_embed_diagonal i D)).mul
    (preserves_embed_list i L')

theorem preserves (g : I → Matrix (Fin n) (Fin n) ℚ) : Preserves e g := by
  classical
  have key : ∀ s : Finset I,
      Preserves e (fun j => if j ∈ s then g j else (1 : Matrix (Fin n) (Fin n) ℚ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun j : I => if j ∈ (∅ : Finset I) then g j else (1 : Matrix (Fin n) (Fin n) ℚ)) =
          1 := by funext j; simp
      rw [this]
      exact preserves_one
    | insert i s hi ih =>
      have : (fun j => if j ∈ insert i s then g j else (1 : Matrix (Fin n) (Fin n) ℚ)) =
          (fun j => if j ∈ s then g j else 1) * embed i (g i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hi, embed]
        · simp [hj, embed]
      rw [this]
      exact ih.mul (preserves_embed i (g i))
  simpa using key Finset.univ

variable (e) in
/-- **Stability.** Right translation by any family of rational matrices preserves the Lie span
over `ℚ`. -/
theorem subst_mem_lieSpan (g : I → Matrix (Fin n) (Fin n) ℚ) {p : MvPolynomial (Var I n) ℚ}
    (hp : p ∈ lieSpan ℚ e) : subst g p ∈ lieSpan ℚ e :=
  preserves g p hp

end Generation

end Langlands.Representation.GLHighestWeight
