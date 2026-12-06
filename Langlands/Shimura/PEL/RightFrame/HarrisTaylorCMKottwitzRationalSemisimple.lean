import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Mathlib.FieldTheory.Separable

/-! # Semisimplicity of rational similitudes in the division case -/

noncomputable section

set_option autoImplicit false

open NumberField
open scoped TensorProduct

namespace Langlands.Shimura.KottwitzReal

variable {E F A : Type*}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The endomorphism action of the rational algebra in the complex matrix
coordinates at a real place. -/
def rationalMatrixEndHom (τ : E →+* ℝ) : A →ₐ[ℚ] Module.End ℂ (Fin n → ℂ) :=
  let e := Pi.evalAlgHom ℝ (fun _ : E →+* ℝ => Matrix (Fin n) (Fin n) ℂ) τ
  (Matrix.toLinAlgEquiv'.toAlgHom.restrictScalars ℚ).comp
    (((e.comp (D.realMatrixEquiv C).toAlgHom).restrictScalars ℚ).comp
      Algebra.TensorProduct.includeRight)

/-- Every rational similitude of a division algebra is semisimple in the real
matrix coordinates of the Harris group. -/
theorem isSemisimple_diagonalPoints_of_division (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (γ : D.rationalInvolution.similitudes) :
    IsSemisimple D C (D.rationalInvolution.diagonalPoints ℝ γ) := by
  let : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  let : NoZeroDivisors A := ⟨fun {a b} hab => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · obtain ⟨u, rfl⟩ := hdiv a ha
      exact Or.inr (u.mul_right_inj.mp (hab.trans (mul_zero _).symm))⟩
  let : IsDomain A := NoZeroDivisors.to_isDomain A
  let : Module.Finite ℚ A := D.finite_rat
  let a : A := γ.val.1
  let p := minpoly ℚ a
  have hp : p.Separable := (minpoly.irreducible (IsIntegral.of_finite ℚ a)).separable
  intro τ
  let ψ := rationalMatrixEndHom D C τ
  change (ψ a).IsSemisimple
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (hp.map (f := algebraMap ℚ ℂ)).squarefree
  have hmap := Polynomial.map_aeval_eq_aeval_map (φ := algebraMap ℚ ℂ) (ψ := ψ.toRingHom) (by
    apply RingHom.ext
    intro q
    change algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) (algebraMap ℚ ℂ q) =
      ψ (algebraMap ℚ A q)
    rw [ψ.commutes, IsScalarTower.algebraMap_apply ℚ ℂ (Module.End ℂ (Fin n → ℂ))]) p a
  have hzero : Polynomial.aeval a p = 0 := minpoly.aeval ℚ a
  rw [hzero, map_zero] at hmap
  exact hmap.symm

end Langlands.Shimura.KottwitzReal
