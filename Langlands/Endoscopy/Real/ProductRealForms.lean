import Langlands.Endoscopy.Real.ProductDeterminant
import Langlands.Endoscopy.Real.ProductRealRows

/-! # Forms and determinants for the real standard rows -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean _root_.Matrix

theorem RealLine.sign_apply (ε : ℤˣ) (w : RealWeil) :
    RealLine.sign ε w = if w.parity then Units.map (Int.castRingHom ℂ).toMonoidHom ε else 1 :=
  rfl

/-- Extend a sign on the component group to the real Weil group. -/
def realMark : ℤˣ →* (RealWeil →* ℂˣ) where
  toFun ε := (RealLine.sign ε).toMonoidHom
  map_one' := by
    apply MonoidHom.ext
    intro w
    change (if w.parity then Units.map (Int.castRingHom ℂ).toMonoidHom 1 else 1) = 1
    simp
  map_mul' a b := by
    apply MonoidHom.ext
    intro w
    change RealLine.sign (a * b) w = RealLine.sign a w * RealLine.sign b w
    cases h : w.parity <;> simp [RealLine.sign_apply, h]

theorem realMark_sq (ε : ℤˣ) : realMark ε ^ 2 = 1 := by
  rw [← map_pow, show ε ^ 2 = 1 by rcases Int.units_eq_one_or ε with rfl|rfl <;> simp, map_one]

namespace RealLine

theorem det (ε : ℤˣ) : GeneralLinearGroup.det.comp (gl ε) = realMark ε := by
  apply MonoidHom.ext
  intro w
  apply Units.ext
  change (gl ε w).val.det = (sign ε w : ℂ)
  rw [det_fin_one]
  rfl

theorem parity (ε : ℤˣ) : HasParity (.untwisted _) (gl ε) 1 := by
  apply (parityMatrix _ _ _ _ _).mpr
  refine ⟨.inl rfl, 1, fun w => ?_, ?_⟩
  · change (gl ε w).valᵀ * 1 * (gl ε w).val = 1
    rw [mul_one]
    ext i j
    fin_cases i; fin_cases j
    simp only [mul_apply, Fin.sum_univ_one, transpose_apply, one_apply_eq]
    have h := realMark_sq ε
    rw [sq] at h
    exact congrArg (fun f : RealWeil →* ℂˣ => (f w : ℂ)) h
  · change (1 : Matrix (Fin 1) (Fin 1) ℂ)ᵀ = (1 : ℂ) • (1 * (gl ε 1).val)
    simp

end RealLine

namespace RealPlane

private theorem sign_at_neg_one (k : ℕ) : (angular k (-1) : ℂ) = (-1 : ℂ) ^ k := by
  rw [angular_apply]
  simp

theorem det {k : ℕ} {ε : ℤˣ} (hk : (-1 : ℂ) ^ k = ((ε : ℤ) : ℂ)) :
    GeneralLinearGroup.det.comp (gl (angular k)) = realMark (-ε) := by
  apply MonoidHom.ext
  intro w
  apply Units.ext
  change (gl (angular k) w).val.det = (RealLine.sign (-ε) w : ℂ)
  have hn := (angular k w.complexPart).ne_zero
  cases h : w.parity with
  | false =>
    rw [gl_even _ _ h, angular_star, Units.val_inv_eq_inv_val, det_diagonal]
    simp [Fin.prod_univ_two, hn, RealLine.sign_apply, h]
  | true =>
    rw [gl_odd _ _ h, angular_star, Units.val_inv_eq_inv_val, sign_at_neg_one, hk]
    simp [det_fin_two, hn, RealLine.sign_apply, h]

/-- The two isotropic lines are paired with relative coefficient `a`. -/
def form (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;a,0]

theorem parity {k : ℕ} {a : ℂ} (ha : a = 1 ∨ a = -1) (hk : (-1 : ℂ) ^ k = a) :
    HasParity (.untwisted _) (gl (angular k)) a := by
  have hn : (form a).det ≠ 0 := by
    rcases ha with rfl|rfl <;> simp [form, det_fin_two]
  apply (parityMatrix _ _ _ _ _).mpr
  refine ⟨ha, GeneralLinearGroup.mkOfDetNeZero _ hn, fun w => ?_, ?_⟩
  · change (gl (angular k) w).valᵀ * form a * (gl (angular k) w).val = form a
    have hz := (angular k w.complexPart).ne_zero
    cases h : w.parity with
    | false =>
      rw [gl_even _ _ h, angular_star, Units.val_inv_eq_inv_val]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [form, diagonal, mul_apply, hz, mul_comm, mul_assoc]
    | true =>
      rw [gl_odd _ _ h, angular_star, Units.val_inv_eq_inv_val, sign_at_neg_one, hk]
      ext i j
      rcases ha with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
        simp [form, mul_apply, Fin.sum_univ_two, hz]
  · change (form a)ᵀ = a • (form a * (gl (angular k) 1).val)
    rw [map_one, Units.val_one, mul_one]
    ext i j
    rcases ha with rfl|rfl <;> fin_cases i <;> fin_cases j <;> simp [form]

end RealPlane

/-- Representatives of the real constituent classes. -/
def rowRep : (c : Kind) → ℕ → LRep .archimedean RealWeil c.rank
  | .line ε, _ => RealLine.parameter ε
  | .orthogonal, k | .symplectic, k => RealPlane.parameter (RealPlane.angular k)

theorem rowRep_class (c : Kind) (k : ℕ) : lClassOf (rowRep c k) = realRow c k := by
  cases c <;> rfl

theorem rowRep_det {c : Kind} {k : ℕ} (h : c.Weight k) :
    GeneralLinearGroup.det.comp (rowRep c k).val = realMark c.detSign := by
  cases c with
  | line ε => exact RealLine.det ε
  | orthogonal =>
    have hk : Even k := h.2
    exact RealPlane.det (ε := 1) (k := k) (by simp [hk.neg_one_pow])
  | symplectic =>
    have hk : Odd k := h
    have hd := RealPlane.det (ε := -1) (k := k) (by simp [hk.neg_one_pow])
    rw [neg_neg] at hd
    exact hd

theorem rowRep_parity {c : Kind} {k : ℕ} (h : c.Weight k) :
    HasParity (.untwisted _) (rowRep c k).val (if c = .symplectic then -1 else 1) := by
  cases c with
  | line ε => exact RealLine.parity ε
  | orthogonal =>
    have hk : Even k := h.2
    exact RealPlane.parity (.inl rfl) hk.neg_one_pow
  | symplectic =>
    have hk : Odd k := h
    exact RealPlane.parity (.inr rfl) hk.neg_one_pow

theorem sumDet_realSum (s : Shape) (k : s.I → ℕ) (h : ∀ i, (s.kind i).Weight (k i)) :
    sumDet (realSum s k) = realMark s.eta := by
  apply MonoidHom.ext
  intro w
  let ev := (MonoidHom.eval w : (RealWeil →* ℂˣ) →* ℂˣ).comp realMark
  rw [realSum, sumDet_assemble, Shape.eta]
  refine Eq.trans ?_ (map_prod ev (fun i => (s.kind i).detSign) Finset.univ).symm
  apply Finset.prod_congr rfl
  intro i _
  rw [realRows, ← rowRep_class]
  exact DFunLike.congr_fun (rowRep_det (h i)) w

end Langlands.Endoscopy.Real.ProductGlobalization
