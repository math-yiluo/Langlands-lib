import Langlands.Covering.KazhdanPatterson.KPTraceAbelTranslation
import Langlands.BaseChange.ArchimedeanRadicalDiscriminant

/-! # The Abel identity in real parabolic normalization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.BlockShape BaseChange BaseChange.TwistedLocalDescent
open Langlands.Archimedean Langlands.Global.RankinSelbergGlobal.RealIwasawa
open _root_.MeasureTheory RealTriangularLift KPArchRadial
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open scoped Classical CompactlySupported Matrix.Norms.Operator

variable {m : ℕ}
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)
local notation "B" => (singletons m)

/-- Half-modulus of the standard real Borel, on a diagonal of units. -/
def realSplitModulus (a : Fin m → ℝˣ) : ℝ :=
  archimedeanLeviHalfModulus (singletons m) (singletonLevi ℝ a)

private theorem prod_pairs (t : A) :
    (∏ p : UpperEntryPair m, (Real.exp (t p.1.1) * Real.exp (t p.1.2))) =
      (∏ i, Real.exp (t i)) ^ (m-1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    let e := Equiv.ofBijective (realRowIndex k) (realRowIndex_bijective k)
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    change (∏ p : UpperEntryPair k, (Real.exp (t p.1.1.succ) * Real.exp (t p.1.2.succ))) *
      (∏ i : Fin k, (Real.exp (t 0) * Real.exp (t i.succ))) = _
    rw [ih (fun i => t i.succ), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fin.prod_univ_succ, Nat.add_sub_cancel, mul_pow,
      mul_left_comm]
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, ← pow_succ]

private theorem singleton_det (a : Fin m → ℝˣ) (i : Fin m) :
    ((singletonLevi ℝ a) i).val.det = (a i : ℝ) := by
  change Matrix.det ((GeneralLinear.scalar (a i)).val : Matrix (Fin 1) (Fin 1) ℝ) = _
  rw [Matrix.det_fin_one]
  simp

private theorem abs_lowerAdjoint (a : Fin m → ℝˣ) :
    |(lowerAdjoint B (singletonLevi ℝ a)).det| =
      ∏ p : UpperEntryPair m, |(a p.1.2 : ℝ)| / |(a p.1.1 : ℝ)| := by
  rw [det_lowerAdjoint, Finset.prod_subtype _ (p := fun q : Fin m × Fin m => q.2 < q.1)
    (fun p => by simp), Finset.abs_prod]
  let e : {q : Fin m × Fin m // q.2 < q.1} ≃ UpperEntryPair m :=
    { toFun := fun p => ⟨p.val.swap,p.property⟩
      invFun := fun p => ⟨p.val.swap,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.prod_equiv e _ _ fun p => ?_
  change |((singletonLevi ℝ a) p.1.1).val.det ^ 1 *
    (((singletonLevi ℝ a) p.1.2)⁻¹).val.det ^ 1| = |(a p.1.1 : ℝ)| / |(a p.1.2 : ℝ)|
  rw [pow_one, pow_one, ← Pi.inv_apply, ← map_inv, singleton_det, singleton_det,
    Pi.inv_apply, Units.val_inv_eq_inv_val, abs_mul, abs_inv, div_eq_mul_inv]

theorem realSplitModulus_pos (a : Fin m → ℝˣ) : 0 < realSplitModulus a :=
  archimedeanLeviHalfModulus_pos _ _

theorem realSplitModulus_mul_detFactor (a : Fin m → ℝˣ) (t : A)
    (ht : ∀ i, Real.exp (t i) = |(a i : ℝ)|) : realSplitModulus a * detFactor t = rowWeight t := by
  have hp : 0 < rowWeight t := Finset.prod_pos fun _ _ => Real.exp_pos _
  have hq : 0 < ∏ p : UpperEntryPair m, Real.exp (t p.1.2) :=
    Finset.prod_pos fun _ _ => Real.exp_pos _
  rw [realSplitModulus, archimedeanLeviHalfModulus, Algebra.norm_self, MonoidHom.id_apply,
    abs_lowerAdjoint, detFactor, ← prod_pairs]
  simp only [← ht, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [← Real.sqrt_mul (by positivity)]
  unfold rowWeight at hp ⊢
  rw [inv_div, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hq.ne',
    ← sq, Real.sqrt_sq hp.le]

private theorem split_diag_orthogonal (a : Fin m → ℝˣ) (t : A)
    (ht : ∀ i, Real.exp (t i) = |(a i : ℝ)|) :
    ∃ k : unitaryCompact ℝ m, diagonalUnits a = k.val * torus t := by
  let b := fun i => Units.mk0 (Real.exp (t i)) (Real.exp_pos _).ne'
  have he : torus t = diagonalUnits b := Units.ext rfl
  refine ⟨⟨diagonalUnits (a / b),?_⟩,?_⟩
  · apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    rw [diagonalUnits_val, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    simp only [Pi.div_apply, Units.val_div_eq_div_val, b, Units.val_mk0, ← sq,
      div_pow, ht, sq_abs, div_self (pow_ne_zero 2 (a i).ne_zero)]
  · change diagonalUnits a = diagonalUnits (a / b) * torus t
    rw [he, ← map_mul, div_mul_cancel]

variable {E : Type} [Group E] [TopologicalSpace E]
  {D : RealSpinCover m E} {f : C_c(Langlands.GeneralLinear m ℝ,ℂ)} {u : E → ℂ}
  [MeasurableSpace (upperUnipotent m ℝ)] [BorelSpace (upperUnipotent m ℝ)]

theorem RealSpinCover.IsAbelPair.split_modulus (h : D.IsAbelPair f u) (a : Fin m → ℝˣ)
    (t : A) (ht : ∀ i, Real.exp (t i) = |(a i : ℝ)|) :
    realSplitModulus a • (∫ v : N, f (diagonalUnits a * v.val) ∂realUnipotentVolume) =
      realSplitModulus (a ^ 2) •
        (∫ v : N, u (D.lift ((2 : ℝ) • t,v)) ∂realUnipotentVolume) := by
  obtain ⟨k,hk⟩ := split_diag_orthogonal a t ht
  have hf : (fun v : N => f (diagonalUnits a * v.val)) =
      fun v : N => f ((linear m).lift (t,v)) := by
    funext v
    rw [hk, mul_assoc, h.1]
    rfl
  have ht' : ∀ i, Real.exp (((2 : ℝ) • t) i) = |((a ^ 2) i : ℝ)| := by
    intro i
    rw [two_smul, Pi.add_apply, Real.exp_add, ht, Pi.pow_apply, Units.val_pow_eq_pow_val, abs_pow, sq]
  have hp : 0 < detFactor t := by unfold detFactor; positivity
  have he := h.2.2.2.2.2 t
  rw [← abel_eq_integral_entry, ← abel_eq_integral_entry, abel, abel,
    ← realSplitModulus_mul_detFactor a t ht, ← realSplitModulus_mul_detFactor (a ^ 2) _ ht',
    two_smul, detFactor_add, ← two_smul ℝ t] at he
  rw [hf, Complex.real_smul, Complex.real_smul]
  simp only [Complex.ofReal_mul, RealTriangularLift.average] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp.ne'))
  linear_combination he

end Langlands.KazhdanPatterson
