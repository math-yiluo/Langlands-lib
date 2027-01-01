import Langlands.Endoscopy.Real.TemperedParameter.Presentation

/-! # Angular determinant of a real unitary parameter -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.Weil.Archimedean
open Langlands.Endoscopy.Real.TemperedParameter
open UnitaryMonomial
open scoped _root_.Matrix

variable {N : ℕ} {D : UData N} {φ ψ : UnitaryParameter N} {z : ℂˣ}

/-- Total angular weight of the standard parameter on the complex Weil group. -/
def unitaryCentralWeight (D : UData N) : ℤ :=
  (∑ l, D.weight l) + ∑ j, 2 * (D.block j).1

private theorem det_equiv (hp : UnitaryParameter.Equiv φ ψ) (z : ℂˣ) :
    (ψ.param.hom (RealWeil.ofComplex z)).left.val.det =
      (φ.param.hom (RealWeil.ofComplex z)).left.val.det := by
  obtain ⟨g,hg⟩ := hp
  have h := congrArg SemidirectProduct.left (hg (RealWeil.ofComplex z))
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, ψ.param.proj,
    action_ofComplex, MulAut.one_apply] at h
  have he : g * (φ.param.hom (RealWeil.ofComplex z)).left =
      (ψ.param.hom (RealWeil.ofComplex z)).left * g := by simpa using h
  have e := congrArg (fun a => a.val.det) he
  simp only [Units.val_mul, Matrix.det_mul] at e
  rw [mul_comm] at e
  exact mul_right_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero g) e.symm

private theorem powers {ι : Type} (s : Finset ι) (f : ι → ℤ) (z : ℂˣ) :
    (∏ i ∈ s, (z : ℂ) ^ f i) = (z : ℂ) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ z.ne_zero, ih]

private theorem pair_value (p : ℤ × ℝ) (hz : ‖(z : ℂ)‖ = 1) :
    (UData.blockChar p z : ℂ) * (UData.blockDual p z : ℂ) = (z : ℂ) ^ (2 * p.1) := by
  have he : UData.blockChar p z * UData.blockDual p z =
      UnitChar.angular p.1 z * UnitChar.angular p.1 z := by
    simp only [UData.blockChar, UData.blockDual, ContinuousMonoidHom.mul_apply,
      UnitChar.inv_apply]
    rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
  rw [← Units.val_mul, he, Units.val_mul, UnitChar.angular_apply, hz, Complex.ofReal_one,
    div_one, two_mul, zpow_add₀ z.ne_zero]

private theorem datum_value (D : UData N) (hz : ‖(z : ℂ)‖ = 1) :
    (∏ k, (D.datum.ψ k z : ℂ)) = (z : ℂ) ^ unitaryCentralWeight D := by
  rw [unitaryCentralWeight, zpow_add₀ z.ne_zero, ← powers, ← powers,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun l _ => ?_
    rw [Fintype.prod_unique]
    change (UnitChar.angular (D.weight l) z : ℂ) = _
    rw [UnitChar.angular_apply, hz, Complex.ofReal_one, div_one]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique]
    exact pair_value (D.block j) hz

/-- The determinant on the unit circle is insensitive to the choice of coordinates. -/
theorem unitary_angular_det (hN : 0 < N) (hp : UnitaryParameter.Equiv D.parameter ψ)
    (hz : ‖(z : ℂ)‖ = 1) :
    (ψ.param.hom (RealWeil.ofComplex z)).left.val.det = (z : ℂ) ^ unitaryCentralWeight D := by
  rw [det_equiv hp, UData.parameter, dite_eq_left hN]
  let e : Fin N ≃ D.Coord := Fintype.equivOfCardEq (by rw [D.card_coord, Fintype.card_fin])
  change (Langlands.Endoscopy.Real.Unitary.restriction
    ((D.datum.reindex e).toSection hN) z).val.det = _
  rw [UDatum.restriction_toSection, diagGL_val, Matrix.det_diagonal]
  exact (Equiv.prod_comp e (fun k => (D.datum.ψ k z : ℂ))).trans (datum_value D hz)

/-- There is exactly one residual coordinate and there are no paired blocks. -/
theorem unitary_line_ranks (x : Fin N) (hs : Subsingleton (Fin N)) (D : UData N) :
    D.blocks = 0 ∧ D.residualRank = 1 := by
  have hn : N ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.mpr hs
  have hr := D.rank
  have hx := x.isLt
  omega

/-- In dimension one the whole angular determinant is a single residual character. -/
theorem unitary_line_value (x : Fin N) (hs : Subsingleton (Fin N))
    (l : Fin D.residualRank) (hp : UnitaryParameter.Equiv D.parameter ψ)
    (hz : ‖(z : ℂ)‖ = 1) :
    (ψ.param.hom (RealWeil.ofComplex z)).left.val x x = (z : ℂ) ^ D.weight l := by
  have hN : 0 < N := Nat.zero_lt_of_lt x.isLt
  obtain ⟨hb,hr⟩ := unitary_line_ranks x hs D
  have : IsEmpty (Fin D.blocks) := by rw [hb]; infer_instance
  have hw : unitaryCentralWeight D = D.weight l := by
    rw [unitaryCentralWeight, Fintype.sum_eq_single l (fun i hi => (hi (Fin.ext (by omega))).elim)]
    simp
  rw [← hw, ← unitary_angular_det hN hp hz]
  generalize (ψ.param.hom (RealWeil.ofComplex z)).left.val = A
  have ha : A = Matrix.diagonal (fun i => A i i) := by
    ext i j
    rw [hs.elim i j, Matrix.diagonal_apply_eq]
  conv => rhs; rw [ha, Matrix.det_diagonal, Fintype.prod_eq_single x (fun y h => (h (hs.elim y x)).elim)]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
