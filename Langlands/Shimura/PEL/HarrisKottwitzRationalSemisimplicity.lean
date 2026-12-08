import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.DivisionCondition
import Mathlib.RingTheory.Polynomial.Tower

/-! # Semisimplicity of rational Harris similitudes at infinity -/

noncomputable section

open Algebra NumberField

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- In the division case every rational similitude has semisimple matrices
at the real places. -/
theorem isSemisimple_diagonalPoints_of_isDivision
    (hD : D.IsDivision) (γ : D.rationalInvolution.similitudes) :
    IsSemisimple D C (D.rationalInvolution.diagonalPoints ℝ γ) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : IsSimpleModule A A := D.isDivision_iff_isSimpleModule.mp hD
  let : Nontrivial A := IsSimpleModule.nontrivial A A
  let : NoZeroDivisors A := ⟨fun {x y} hxy => or_iff_not_imp_left.mpr fun hx =>
    (hD x hx).mul_right_inj.mp (hxy.trans (mul_zero x).symm)⟩
  let : IsDomain A := NoZeroDivisors.to_isDomain _
  let x : A := D.rationalInvolution.underlyingUnit γ
  have hsep : (minpoly ℚ x).Separable :=
    (minpoly.irreducible (IsIntegral.of_finite ℚ x)).separable
  intro τ
  let matrices : A →ₐ[ℚ] Matrix (Fin n) (Fin n) ℂ :=
    (((Pi.evalAlgHom ℝ (fun _ : E →+* ℝ => Matrix (Fin n) (Fin n) ℂ) τ).comp
        (D.realMatrixEquiv C).toAlgHom).restrictScalars ℚ).comp
      Algebra.TensorProduct.includeRight
  let action : A →ₐ[ℚ] Module.End ℂ (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv'.toAlgHom.restrictScalars ℚ).comp matrices
  change (action x).IsSemisimple
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (hsep.map (f := algebraMap ℚ ℂ)).squarefree
  rw [Polynomial.aeval_map_algebraMap]
  exact minpoly.aeval_algHom ℚ action x

end Langlands.Shimura.KottwitzReal
