import Langlands.Representation.GLHighestWeight.DeterminantTwist
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.Basic

/-! # Derivatives and brackets of the determinant-twisted highest weight model

See the paired Markdown.
-/

noncomputable section

open scoped Matrix DualNumber
open Matrix (GeneralLinearGroup)
open MvPolynomial TrivSqZeroExt

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

section Polynomial

variable {A : Type*}

/-- The first component of a rational polynomial evaluated at dual numbers is its value at the
first components. -/
theorem fst_aeval_dualNumber (p : MvPolynomial A ℚ) (x x' : A → ℂ) :
    fst (aeval (fun a => (inl (x a) + inr (x' a) : ℂ[ε])) p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C q => rw [aeval_C, aeval_C, algebraMap_eq_inl', fst_inl]
  | add p q hp hq => rw [map_add, map_add, fst_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, fst_mul, hp, aeval_X, aeval_X, fst_add, fst_inl, fst_inr, add_zero]

/-- The derivative of a rational polynomial along a differentiable curve is the dual part of its
value at the dual numbers formed by the point and the velocity. -/
theorem hasDerivAt_aeval_dualNumber (p : MvPolynomial A ℚ) {x : ℝ → A → ℂ} {x' : A → ℂ}
    {t₀ : ℝ} (hx : ∀ a, HasDerivAt (fun t => x t a) (x' a) t₀) :
    HasDerivAt (fun t => aeval (x t) p)
      (snd (aeval (fun a => (inl (x t₀ a) + inr (x' a) : ℂ[ε])) p)) t₀ := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp only [aeval_C, algebraMap_eq_inl', snd_inl]
    exact hasDerivAt_const t₀ _
  | add p q hp hq =>
    simp only [map_add, snd_add]
    exact hp.add hq
  | mul_X p a hp =>
    simp only [map_mul, aeval_X, DualNumber.snd_mul, fst_aeval_dualNumber, fst_add, fst_inl,
      fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add]
    convert hp.mul (hx a) using 1
    ring

end Polynomial

section Determinant

variable {m : ℕ}

/-- The determinant is the evaluation of the generic determinant at the entries. -/
theorem det_eq_aeval_mvPolynomialX {S : Type*} [CommRing S] [Algebra ℚ S]
    (M : Matrix (Fin m) (Fin m) S) :
    M.det = aeval (fun v : Fin m × Fin m => M v.1 v.2)
      (Matrix.mvPolynomialX (Fin m) (Fin m) ℚ).det := by
  rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]

/-- The derivative of the determinant along a curve through the identity is the trace of the
velocity. -/
theorem hasDerivAt_det_of_eq_one {γ : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Z : Matrix (Fin m) (Fin m) ℂ} {t₀ : ℝ} (h0 : γ t₀ = 1)
    (hγ : ∀ a b, HasDerivAt (fun t => γ t a b) (Z a b) t₀) :
    HasDerivAt (fun t => (γ t).det) Z.trace t₀ := by
  have h := hasDerivAt_aeval_dualNumber (Matrix.mvPolynomialX (Fin m) (Fin m) ℚ).det
    (x := fun t v => γ t v.1 v.2) (x' := fun v => Z v.1 v.2) (t₀ := t₀) (fun v => hγ v.1 v.2)
  rw [show (fun t => aeval (fun v : Fin m × Fin m => γ t v.1 v.2)
      (Matrix.mvPolynomialX (Fin m) (Fin m) ℚ).det) = fun t => (γ t).det from
    funext fun t => (det_eq_aeval_mvPolynomialX (γ t)).symm] at h
  convert h using 1
  have key : aeval (fun v : Fin m × Fin m => (inl (γ t₀ v.1 v.2) + inr (Z v.1 v.2) : ℂ[ε]))
      (Matrix.mvPolynomialX (Fin m) (Fin m) ℚ).det = ((1 : Matrix (Fin m) (Fin m) ℂ[ε]) + (ε : ℂ[ε]) • Z.map (inl : ℂ → ℂ[ε])).det := by
    rw [det_eq_aeval_mvPolynomialX ((1 : Matrix (Fin m) (Fin m) ℂ[ε]) + (ε : ℂ[ε]) • Z.map (inl : ℂ → ℂ[ε]))]
    refine congrArg (fun f => aeval f (Matrix.mvPolynomialX (Fin m) (Fin m) ℚ).det)
      (funext fun v => ?_)
    rw [h0]
    ext <;> by_cases hv : v.1 = v.2 <;> simp [Matrix.one_apply, hv]
  rw [key, Matrix.det_one_add_smul, DualNumber.eps_pow_two, mul_zero, add_zero]
  simp [Matrix.trace, fst_sum]

/-- The derivative of a product of integral powers of determinants along a family of curves
through the identity. -/
theorem hasDerivAt_prod_det_zpow {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℤ)
    {γ : ℝ → I → Matrix (Fin m) (Fin m) ℂ} {Z : I → Matrix (Fin m) (Fin m) ℂ} {t₀ : ℝ}
    (h0 : ∀ i, γ t₀ i = 1) (hγ : ∀ i a b, HasDerivAt (fun t => γ t i a b) (Z i a b) t₀) :
    HasDerivAt (fun t => ∏ i, (γ t i).det ^ c i) (∑ i, (c i : ℂ) * (Z i).trace) t₀ := by
  have hz (i : I) : HasDerivAt (fun t => (γ t i).det ^ c i) ((c i : ℂ) * (Z i).trace) t₀ := by
    have hd := hasDerivAt_det_of_eq_one (h0 i) (hγ i)
    have hp := (hasDerivAt_zpow (c i) (γ t₀ i).det (Or.inl (by simp [h0 i]))).comp t₀ hd
    simpa [h0 i, Function.comp_def] using hp
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => (γ t i).det ^ c i) (fun i _ => hz i)
  simpa [h0] using h

end Determinant

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (e : I → Fin n → ℕ) (c : I → ℤ)

/-- An entry of the polynomial model is the evaluation of the corresponding polynomial at the
matrix entries. -/
theorem hwEval_apply_eq_aeval {S : Type*} [CommRing S] [Algebra ℚ S]
    (g : I → Matrix (Fin n) (Fin n) S) (j l : Fin (hwDim e)) :
    hwEval e g j l = aeval (fun v : Var I n => g v.1 v.2.1 v.2.2) (hwMatrix e j l) :=
  rfl

/-- The matrix of the differential of the polynomial model commutes with ring homomorphisms. -/
theorem hwLie_map {S T : Type*} [CommRing S] [Algebra ℚ S] [CommRing T] [Algebra ℚ T]
    (f : S →+* T) (Z : I → Matrix (Fin n) (Fin n) S) :
    hwLie e (fun i => (Z i).map f) = (hwLie e Z).map f := by
  change hwLie e (fun i => (Z i).map f) = f.mapMatrix (hwLie e Z)
  simp only [hwLie, map_sum, RingHom.mapMatrix_apply, Matrix.map_smul' f _ _ (map_mul f),
    Matrix.map_apply, Matrix.map_map]
  rw [show (⇑f ∘ ⇑(algebraMap ℚ S)) = ⇑(algebraMap ℚ T) from funext f.map_rat_algebraMap]

/-- The entries of the determinant-twisted model: a product of integral powers of determinants
times a rational polynomial in the matrix entries. -/
theorem hwTwist_val_apply (g : I → GeneralLinearGroup (Fin n) ℂ) (j l : Fin (hwDim e)) :
    (hwTwist e c g).val j l = (∏ i, (g i).val.det ^ c i) *
      aeval (fun v : Var I n => (g v.1).val v.2.1 v.2.2) (hwMatrix e j l) := by
  change (((∏ i, Matrix.GeneralLinearGroup.det (g i) ^ c i : ℂˣ) : ℂ) •
    hwEval e (fun i => (g i).val)) j l = _
  rw [Matrix.smul_apply, smul_eq_mul, Units.coe_prod, hwEval_apply_eq_aeval]
  simp only [Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply]

/-- The derivative of the determinant-twisted model along a curve through the identity is the
matrix of its differential at the velocity. -/
theorem hasDerivAt_hwTwist {γ : ℝ → I → GeneralLinearGroup (Fin n) ℂ}
    {Z : I → Matrix (Fin n) (Fin n) ℂ} {t₀ : ℝ} (h0 : γ t₀ = 1)
    (hγ : ∀ i a b, HasDerivAt (fun t => (γ t i).val a b) (Z i a b) t₀) (j l : Fin (hwDim e)) :
    HasDerivAt (fun t => (hwTwist e c (γ t)).val j l) (hwTwistLie e c Z j l) t₀ := by
  have h1 (i : I) : (γ t₀ i).val = 1 := by rw [h0]; rfl
  have hfun : (fun t => (hwTwist e c (γ t)).val j l) = fun t => (∏ i, (γ t i).val.det ^ c i) *
      aeval (fun v : Var I n => (γ t v.1).val v.2.1 v.2.2) (hwMatrix e j l) :=
    funext fun t => hwTwist_val_apply e c (γ t) j l
  rw [hfun]
  have hdet := hasDerivAt_prod_det_zpow c (γ := fun t i => (γ t i).val) h1 hγ
  have hev := hasDerivAt_aeval_dualNumber (hwMatrix e j l)
    (x := fun t (v : Var I n) => (γ t v.1).val v.2.1 v.2.2)
    (x' := fun v => Z v.1 v.2.1 v.2.2) (t₀ := t₀) (fun v => hγ v.1 v.2.1 v.2.2)
  have hx0 : aeval (fun v : Var I n => (γ t₀ v.1).val v.2.1 v.2.2) (hwMatrix e j l) =
      (1 : Matrix (Fin (hwDim e)) (Fin (hwDim e)) ℂ) j l := by
    rw [← hwEval_apply_eq_aeval e (fun i => (γ t₀ i).val),
      show (fun i => (γ t₀ i).val) = (1 : I → Matrix (Fin n) (Fin n) ℂ) from funext h1,
      hwEval_one]
  have hsnd : snd (aeval (fun v : Var I n =>
      (inl ((γ t₀ v.1).val v.2.1 v.2.2) + inr (Z v.1 v.2.1 v.2.2) : ℂ[ε])) (hwMatrix e j l)) =
      hwLie e Z j l := by
    have hpt : aeval (fun v : Var I n =>
        (inl ((γ t₀ v.1).val v.2.1 v.2.2) + inr (Z v.1 v.2.1 v.2.2) : ℂ[ε])) (hwMatrix e j l) =
        hwEval e ((1 : I → Matrix (Fin n) (Fin n) ℂ[ε]) +
          (ε : ℂ[ε]) • fun i => (Z i).map (inl : ℂ → ℂ[ε])) j l := by
      rw [hwEval_apply_eq_aeval]
      refine congrArg (fun f => aeval f (hwMatrix e j l)) (funext fun v => ?_)
      simp only [h1]
      ext <;> by_cases hv : v.2.1 = v.2.2 <;> simp [Matrix.one_apply, hv]
    have hmap : hwLie e (fun i => (Z i).map (inl : ℂ → ℂ[ε])) =
        (hwLie e Z).map (inl : ℂ → ℂ[ε]) := by
      exact hwLie_map e (TrivSqZeroExt.inlHom ℂ ℂ) Z
    rw [hpt, hwEval_one_add_smul e ε DualNumber.eps_mul_eps, hmap]
    by_cases hjl : j = l <;> simp [hjl]
  refine (hdet.mul hev).congr_deriv ?_
  rw [hx0, hsnd]
  simp only [hwTwistLie, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1, Matrix.det_one,
    one_zpow, Finset.prod_const_one, one_mul]
  ring

section Lie

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- The matrix of the differential of the polynomial model respects commutators. -/
theorem hwLie_commutator (Z W : I → Matrix (Fin n) (Fin n) S) :
    hwLie e (Z * W - W * Z) = hwLie e Z * hwLie e W - hwLie e W * hwLie e Z := by
  ext j l
  have h := congrArg (fun D : Derivation S (MvPolynomial (Var I n) S) (MvPolynomial (Var I n) S) =>
    D (basisPolyS e S l)) (der_commutator Z W)
  simp only [Derivation.commutator_apply, der_basisPolyS, map_sum, Derivation.map_smul] at h
  have h2 : (∑ m, hwLie e W m l • ∑ j, hwLie e Z j m • basisPolyS e S j) -
      (∑ m, hwLie e Z m l • ∑ j, hwLie e W j m • basisPolyS e S j) =
      ∑ j, (hwLie e Z * hwLie e W - hwLie e W * hwLie e Z) j l • basisPolyS e S j := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, sub_smul, Finset.sum_sub_distrib,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1 <;> rw [Finset.sum_comm] <;> simp only [mul_comm]
  have h3 := congrArg (fun q => coord e S q j) (h.trans h2)
  simpa only [coord_sum] using h3

/-- The matrix of the differential of the determinant-twisted model respects commutators. -/
theorem hwTwistLie_commutator (Z W : I → Matrix (Fin n) (Fin n) S) :
    hwTwistLie e c (Z * W - W * Z) =
      hwTwistLie e c Z * hwTwistLie e c W - hwTwistLie e c W * hwTwistLie e c Z := by
  have htr : ∑ i, (c i : S) * ((Z * W - W * Z) i).trace = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, Matrix.trace_sub,
      Matrix.trace_mul_comm (Z i), sub_self, mul_zero]
  simp only [hwTwistLie, htr, zero_smul, add_zero, hwLie_commutator, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, mul_comm
      (∑ i, (c i : S) * (W i).trace)]
  abel

end Lie

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differential of the determinant-twisted model over `ℂ`, as a homomorphism of Lie
algebras for the commutator brackets. -/
def hwTwistLieHom :
    (I → Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Matrix (Fin (hwDim e)) (Fin (hwDim e)) ℂ where
  toFun := hwTwistLie e c
  map_add' Z W := by
    simp only [hwTwistLie, hwLie, Pi.add_apply, Matrix.add_apply, add_smul,
      Finset.sum_add_distrib, Matrix.trace_add, mul_add]
    abel
  map_smul' t Z := by
    simp only [hwTwistLie, hwLie, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum,
      smul_smul, Matrix.trace_smul, RingHom.id_apply, smul_add, Finset.mul_sum]
    congr 1
    simp only [mul_left_comm]
  map_lie' {Z W} := by
    simp only [Ring.lie_def]
    exact hwTwistLie_commutator e c Z W

theorem hwTwistLieHom_apply (Z : I → Matrix (Fin n) (Fin n) ℂ) :
    hwTwistLieHom e c Z = hwTwistLie e c Z :=
  rfl

end Langlands.Representation.GLHighestWeight
