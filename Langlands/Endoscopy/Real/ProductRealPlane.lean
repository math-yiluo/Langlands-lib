import Langlands.Endoscopy.Real.ProductCMInfinity
import Langlands.Endoscopy.Real.ProductRealModel
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Mathlib.LinearAlgebra.Basis.Fin

/-! # Matrix parameters from induction to the real Weil group -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean _root_.Polynomial

namespace RealPlane

variable (χ : ComplexWeil →ₜ* ℂˣ)

/-- The induced action in the basis given by values at `1` and `j`. -/
def gl : RealWeil →* ComplexGL 2 :=
  (Matrix.GeneralLinearGroup.toLin' (Module.Basis.finTwoProd ℂ)).symm.toMonoidHom.comp
    (twoDimensionalAction χ).toHomUnits

theorem gl_apply (w : RealWeil) : (gl χ w).val =
    LinearMap.toMatrix (Module.Basis.finTwoProd ℂ) (Module.Basis.finTwoProd ℂ)
      (twoDimensionalAction χ w) := rfl

theorem gl_even (w : RealWeil) (h : w.parity = false) :
    (gl χ w).val = Matrix.diagonal ![(χ w.complexPart : ℂ), (χ (star w.complexPart) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gl_apply, LinearMap.toMatrix_apply, twoDimensionalAction_apply, h, Matrix.diagonal]

theorem gl_odd (w : RealWeil) (h : w.parity = true) :
    (gl χ w).val = !![0, (χ w.complexPart : ℂ);
      (χ (star w.complexPart) : ℂ) * (χ (-1) : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gl_apply, LinearMap.toMatrix_apply, twoDimensionalAction_apply, h]

theorem gl_complex (z : ComplexWeil) :
    (gl χ (RealWeil.ofComplex z)).val = !![(χ z : ℂ), 0; 0, (χ (star z) : ℂ)] := by
  rw [gl_even _ _ rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem gl_j : (gl χ RealWeil.j).val = !![0, 1; (χ (-1) : ℂ), 0] := by
  rw [gl_odd _ _ rfl, show RealWeil.j.complexPart = 1 from rfl, star_one, map_one,
    Units.val_one, one_mul]

private theorem continuous_action (x : ℂ × ℂ) : Continuous fun w => twoDimensionalAction χ w x := by
  have hc : IsClopen {w : RealWeil | w.parity = true} :=
    (isClopen_discrete {true}).preimage RealWeil.continuous_parity
  have ha := Units.continuous_val.comp (χ.continuous.comp RealWeil.continuous_complexPart)
  have hb := Units.continuous_val.comp (χ.continuous.comp RealWeil.continuous_complexPart.star)
  simp only [twoDimensionalAction_apply]
  exact Continuous.if (by simp [hc.frontier_eq])
    ((ha.mul continuous_const).prodMk ((hb.mul continuous_const).mul continuous_const))
    ((ha.mul continuous_const).prodMk (hb.mul continuous_const))

theorem continuous_gl : Continuous (gl χ) := by
  have hv : Continuous (fun w => (gl χ w).val) := by
    apply continuous_matrix
    intro i j
    simp only [gl_apply, LinearMap.toMatrix_apply]
    exact ((Module.Basis.finTwoProd ℂ).coord i).continuous_of_finiteDimensional.comp
      (continuous_action χ _)
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  simpa only [Function.comp_def, map_inv] using hv.comp continuous_inv

private theorem semisimple_odd {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Module.End.IsSemisimple (Matrix.toLin' !![0, a; b, 0]) := by
  have hs : !![0, a; b, 0] ^ 2 = (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C (a * b) (n := 2) (by norm_num) (mul_ne_zero ha hb)).squarefree
  rw [map_sub, map_pow, aeval_X, aeval_C, ← Matrix.toLin'_pow, hs, map_smul,
    Matrix.toLin'_one, Algebra.algebraMap_eq_smul_one]
  exact sub_self _

theorem isL : IsL (k := .archimedean) (W := RealWeil) (gl χ) := by
  refine ⟨fun w => ?_, continuous_gl χ, ?_⟩
  · change Module.End.IsSemisimple (Matrix.toLin' (gl χ w).val)
    cases h : w.parity with
    | false => rw [gl_even χ w h]; exact BaseChange.isSemisimple_toLin'_diagonal _
    | true =>
      rw [gl_odd χ w h]
      exact semisimple_odd (Units.ne_zero _) (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
  · intro i j
    refine ⟨MvPolynomial.C ((gl χ 1).val i j), fun _ => ?_⟩
    rw [MvPolynomial.eval_C]
    rfl

def parameter : LRep .archimedean RealWeil 2 := ⟨gl χ, isL χ⟩

end RealPlane

namespace CM.Realized

open Global
open NumberField (IsCMField)

universe u
variable {E : Type u} [Field E] [NumberField E] [IsCMField E] (v : InfinitePlace E)
    {m : InfinitePlace E → ℕ} {B : Axis E} {χ : HeckeCharacter E} (h : Realized m B χ)

include h

theorem model : Model .orthogonal (2 * m v)
    (lClassOf (RealPlane.parameter (complexComponent v χ))) := by
  refine ⟨RealPlane.parameter (complexComponent v χ), rfl, ?_, ?_⟩
  · intro z
    dsimp only [RealPlane.parameter]
    rw [RealPlane.gl_complex, h.component_star, Units.val_inv_eq_inv_val, h.component_matrix]
  · dsimp only [RealPlane.parameter]
    rw [RealPlane.gl_j, h.component_neg_one, Units.val_one, pow_mul, neg_one_sq, one_pow]

theorem model_iff (x : RealLabels 2) :
    Model .orthogonal (2 * m v) x ↔
    x = lClassOf (RealPlane.parameter (complexComponent v χ)) := by
  refine ⟨fun hx => Model.unique hx (h.model v), ?_⟩
  rintro rfl
  exact h.model v

end CM.Realized
end Langlands.Endoscopy.Real.ProductGlobalization
