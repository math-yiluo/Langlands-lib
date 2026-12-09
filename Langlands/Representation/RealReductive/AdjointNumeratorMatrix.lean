import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.WeylDiscriminantPolynomial

/-! # Polynomial numerator of the adjoint matrix -/

noncomputable section

open scoped Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

open private polynomialEval polynomial_apply_mul inverseNumerator polynomial_inverseNumerator
  inverseNumerator_unit from Langlands.Representation.RealReductive.WeylDiscriminantPolynomial

/-- Evaluation of polynomial functions on the ambient algebra at a point. -/
abbrev polynomialFunctionEval {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (x : A) : polynomialFunctions A →+* ℝ :=
  polynomialEval x

@[simp] theorem polynomialFunctionEval_apply {A : Type u} [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] (x : A) (p : polynomialFunctions A) :
    polynomialFunctionEval x p = p.val x := rfl

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private def adjointNumeratorProjection : A →ₗ[ℝ] R.lieAlgebra :=
  let e := R.lieAlgebra.toSubmodule.exists_isCompl
  R.lieAlgebra.toSubmodule.projectionOnto e.choose e.choose_spec

/-- In the chosen Lie algebra basis, the adjoint matrix multiplied by the determinant
of left multiplication has polynomial entries. -/
def adjointNumeratorMatrix :
    Matrix (Fin (Module.finrank ℝ R.lieAlgebra)) (Fin (Module.finrank ℝ R.lieAlgebra))
      (polynomialFunctions A) :=
  let b := Module.finBasis ℝ R.lieAlgebra
  let L i := (b.coord i).comp R.adjointNumeratorProjection
  Matrix.of fun i k =>
    ⟨fun x => L i (x * (b k : A) * inverseNumerator x),
      polynomial_apply_mul
        (fun l => dual_mem_polynomialFunctions (l.comp (LinearMap.mulRight ℝ (b k : A))))
        polynomial_inverseNumerator (L i)⟩

theorem adjointNumeratorMatrix_eval (g : G) :
    (polynomialFunctionEval (R.toUnits g : A)).mapMatrix R.adjointNumeratorMatrix =
      (leftDeterminantPolynomial (A := A)).val (R.toUnits g) •
        LinearMap.toMatrix (Module.finBasis ℝ R.lieAlgebra) (Module.finBasis ℝ R.lieAlgebra)
          (R.adjoint g).toLinearMap := by
  let b := Module.finBasis ℝ R.lieAlgebra
  let a := R.toUnits g
  let L i := (b.coord i).comp R.adjointNumeratorProjection
  let d := (leftDeterminantPolynomial (A := A)).val a
  let M := LinearMap.toMatrix b b (R.adjoint g).toLinearMap
  ext i k
  change L i ((a : A) * (b k : A) * inverseNumerator (a : A)) = d * M i k
  rw [inverseNumerator_unit, mul_smul_comm, map_smul, smul_eq_mul,
    show (leftDeterminantPolynomial (A := A)).val a = d from rfl]
  congr 1
  simp only [L, LinearMap.comp_apply, M, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  rw [show (a : A) * (b k : A) * (↑a⁻¹ : A) = ↑(R.adjoint g (b k)) from
    (R.coe_adjoint_apply g (b k)).symm]
  rw [adjointNumeratorProjection, Submodule.projectionOnto_apply_left]
  rfl

end RealReductiveGroup

end Langlands.RealReductive
