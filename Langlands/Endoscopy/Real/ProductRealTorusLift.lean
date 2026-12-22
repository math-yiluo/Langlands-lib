import Langlands.Endoscopy.Real.ProductRealTorusClasses

/-! # The orthogonal Weil representation attached to a compact torus cocycle -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open Parameter Parameter.GlobalGL Weil.Archimedean _root_.Matrix CM Blocks

namespace CircleCocycle

variable (b : CircleCocycle)

/-- The normalized plane interchanges its two isotropic lines at `j`. -/
def pair : LRep .archimedean RealWeil 2 := RealPlane.parameter b.res

theorem pair_j : (b.pair.val RealWeil.j).val = !![0,1;1,0] := by
  change (RealPlane.gl b.res RealWeil.j).val = _
  rw [RealPlane.gl_j, b.res_neg_one]; rfl

theorem pair_det : GeneralLinearGroup.det.comp b.pair.val = realMark (-1) := by
  refine MonoidHom.ext fun w => Units.ext ?_
  change (RealPlane.gl b.res w).val.det = (RealLine.sign (-1) w : ℂ)
  have hn := (b.res w.complexPart).ne_zero
  cases h : w.parity with
  | false =>
    rw [RealPlane.gl_even _ _ h, res_star, Units.val_inv_eq_inv_val, Matrix.det_diagonal]
    simp [Fin.prod_univ_two, hn, RealLine.sign_apply, h]
  | true =>
    rw [RealPlane.gl_odd _ _ h, res_star, Units.val_inv_eq_inv_val, res_neg_one]
    simp [det_fin_two, hn, RealLine.sign_apply, h]

theorem pair_parity : HasParity (.untwisted _) b.pair.val 1 := by
  have hn : (RealPlane.form 1).det ≠ 0 := by simp [RealPlane.form, det_fin_two]
  apply (parityMatrix _ _ _ _ _).mpr
  refine ⟨.inl rfl, GeneralLinearGroup.mkOfDetNeZero _ hn, fun w => ?_, ?_⟩
  · change (RealPlane.gl b.res w).valᵀ * RealPlane.form 1 * (RealPlane.gl b.res w).val =
      RealPlane.form 1
    have hz := (b.res w.complexPart).ne_zero
    cases h : w.parity with
    | false =>
      rw [RealPlane.gl_even _ _ h, res_star, Units.val_inv_eq_inv_val]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [RealPlane.form, diagonal, mul_apply, hz, mul_comm, mul_assoc]
    | true =>
      rw [RealPlane.gl_odd _ _ h, res_star, Units.val_inv_eq_inv_val, res_neg_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [RealPlane.form, mul_apply, Fin.sum_univ_two, hz]
  · change (RealPlane.form 1)ᵀ = (1 : ℂ) • (RealPlane.form 1 * (RealPlane.gl b.res 1).val)
    rw [map_one, Units.val_one, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RealPlane.form]

theorem pair_trace (z : ComplexWeil) : trace (b.pair.val (RealWeil.ofComplex z)).val =
    (b.res z : ℂ) + (↑(b.res z)⁻¹ : ℂ) := by
  change trace (RealPlane.gl b.res (RealWeil.ofComplex z)).val = _
  rw [RealPlane.gl_complex, trace_fin_two_of, res_star]

theorem pair_trace_odd (w : RealWeil) (h : w.parity = true) : trace (b.pair.val w).val = 0 := by
  change trace (RealPlane.gl b.res w).val = _
  rw [RealPlane.gl_odd _ _ h, trace_fin_two_of, zero_add]

end CircleCocycle

namespace TorusCocycle

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum} {n : ℕ}
  {α : LRep .archimedean RealWeil (2 * (s.NS / 2))} {β : LRep .archimedean RealWeil n}

abbrev Parts (s : Shape) := Index s ⊕ Fin (s.NO % 2)

def size : Parts s → ℕ
  | .inl _ => 2
  | .inr _ => 1

/-- The sign contributed at `j` by all the interchanged pairs. -/
def pairSign (s : Shape) : ℤˣ := (-1) ^ (s.NO / 2)

variable (c : TorusCocycle s)

def block : (i : Parts s) → LRep .archimedean RealWeil (size i)
  | .inl i => (c.corrected i).pair
  | .inr _ => RealLine.parameter (pairSign s)

/-- Enumerate the paired coordinates and the possible middle line. -/
def order (s : Shape) : Fin s.NO ≃ Σ i : Parts s, Fin (size i) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fintype.sum_sum_type]
    simp [size, Index]
    omega)).symm

def lift : LRep .archimedean RealWeil s.NO :=
  (exists_assembled directSumL c.block (order s)).choose

theorem assembled : Assembled c.block (order s) c.lift :=
  (exists_assembled directSumL c.block (order s)).choose_spec

theorem lift_parity : HasParity (.untwisted _) c.lift.val 1 := by
  refine c.assembled.parity (.inl rfl) ?_
  rintro (i | i)
  · exact (c.corrected i).pair_parity
  · exact RealLine.parity _

theorem lift_det : GeneralLinearGroup.det.comp c.lift.val =
    realMark (pairSign s) * realMark (pairSign s) ^ (s.NO % 2) := by
  refine MonoidHom.ext fun w => ?_
  rw [MonoidHom.comp_apply, c.assembled.det, Fintype.prod_sum_type]
  have hp (i : Index s) : GeneralLinearGroup.det ((c.block (.inl i)).val w) = realMark (-1) w :=
    DFunLike.congr_fun (c.corrected i).pair_det w
  have hl (i : Fin (s.NO % 2)) : GeneralLinearGroup.det ((c.block (.inr i)).val w) =
      realMark (pairSign s) w := DFunLike.congr_fun (RealLine.det _) w
  simp only [hp, hl, Finset.prod_const, Finset.card_univ, Index, Fintype.card_fin,
    MonoidHom.mul_apply, MonoidHom.pow_apply, pairSign, map_pow]

theorem lift_det_even (he : Even s.NO) : GeneralLinearGroup.det.comp c.lift.val =
    realMark (pairSign s) := by
  rw [lift_det, Nat.even_iff.mp he]
  exact (congrArg (fun a => realMark (pairSign s) * a) (pow_zero (realMark (pairSign s)))).trans
    (mul_one _)

theorem lift_det_odd (ho : Odd s.NO) : GeneralLinearGroup.det.comp c.lift.val = 1 := by
  rw [lift_det, Nat.odd_iff.mp ho]
  exact (congrArg (fun a => realMark (pairSign s) * a) (pow_one (realMark (pairSign s)))).trans
    ((sq _).symm.trans (realMark_sq _))

theorem lift_trace (w : RealWeil) : trace (c.lift.val w).val =
    (↑(s.NO % 2) : ℂ) * (RealLine.sign (pairSign s) w : ℂ) +
    ∑ i, trace ((c.corrected i).pair.val w).val := by
  have ht (M : Matrix (Σ i : Parts s, Fin (size i)) (Σ i : Parts s, Fin (size i)) ℂ) :
      trace (M.submatrix (order s) (order s)) = trace M :=
    Fintype.sum_equiv (order s) _ _ fun _ => rfl
  have hl (i : Fin (s.NO % 2)) : trace ((c.block (.inr i)).val w).val =
      (RealLine.sign (pairSign s) w : ℂ) := by
    change trace (RealLine.gl (pairSign s) w).val = _
    rw [trace_fin_one]; rfl
  rw [c.assembled, matrix, ht, trace_blockDiagonal', Fintype.sum_sum_type, add_comm]
  simp only [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem lift_trace_complex (z : ComplexWeil) :
    trace (c.lift.val (RealWeil.ofComplex z)).val = c.standardTrace z := by
  rw [lift_trace, show (RealLine.sign (pairSign s) (RealWeil.ofComplex z) : ℂ) = 1 from rfl, mul_one]
  unfold standardTrace
  congr 1
  exact Finset.sum_congr rfl fun i _ => (c.corrected i).pair_trace z

theorem lift_trace_odd (w : RealWeil) (h : w.parity = true) :
    trace (c.lift.val w).val = (↑(s.NO % 2) : ℂ) * (RealLine.sign (pairSign s) w : ℂ) := by
  rw [lift_trace, Finset.sum_eq_zero (fun i _ => (c.corrected i).pair_trace_odd w h), add_zero]

theorem lift_circle : weilCircleTrace c.lift = basedTrace c.character.toMonoidHom := by
  rw [← standardTrace_circle]
  exact funext fun z => c.lift_trace_complex (Circle.toUnits z)

theorem lift_circle_iff (hx : Discrete D x k) (hf : AngularFactors s x α β) :
    weilCircleTrace c.lift = weilCircleTrace β ↔
      ∃ e : Index s → ℤ, c.Cohomologous (ofWeights e) ∧ SignedSpectrum x e := by
  rw [lift_circle, ← standardTrace_circle, standardTrace_iff c hx hf]

end TorusCocycle

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
