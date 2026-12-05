import Langlands.Shimura.Unitary.KottwitzGeometricDescent

/-! # Projections onto matrix positions in a geometric chart -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

universe u v w uS uT

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable [Module.Finite ℚ A]

/-- Keep entries in a prescribed set of positions in every chart factor.
The map on the base chart is extended linearly to the coefficient field. -/
def matrixPositionProjection (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (f : BaseField p →ₐ[ℚ] S) (P : Fin n → Fin n → Prop) :
    (S ⊗[ℚ] A) →ₗ[S] (S ⊗[ℚ] A) :=
  let b := Module.Free.chooseBasis ℚ A
  let M := chartEquiv c.charts
  (b.baseChange S).constr S fun j =>
    AlgebraInvolution.changeCoefficients f
      (M.symm (fun w k l => if P k l then M ((1 : BaseField p) ⊗ₜ[ℚ] b j) w k l else 0))

variable (C : GeometricChart c θ) {e : S →ₐ[ℚ] PadicAlgCl p}

theorem GeometricChart.coordinatesOver_matrixPositionProjection
    (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)
    (P : Fin n → Fin n → Prop) (x : S ⊗[ℚ] A) (i : K →+* ℂ) (k l : Fin n) :
    C.coordinatesOver e (matrixPositionProjection c f P x) i k l =
      if P k l then C.coordinatesOver e x i k l else 0 := by
  let b := Module.Free.chooseBasis ℚ A
  let bS := b.baseChange S
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℚ A)
  have hbase (z : BaseField p ⊗[ℚ] A) :
      C.coordinatesOver e (AlgebraInvolution.changeCoefficients f z) =
        C.coordinatesOver (baseEmbedding p) z := by
    change C.coordinates (AlgebraInvolution.changeCoefficients e
      (AlgebraInvolution.changeCoefficients f z)) =
      C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) z)
    rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, he]
  have hb (j : Module.Free.ChooseBasisIndex ℚ A) :
      C.coordinatesOver e (matrixPositionProjection c f P (bS j)) i k l =
        if P k l then C.coordinatesOver e (bS j) i k l else 0 := by
    have hbj : bS j = AlgebraInvolution.changeCoefficients f ((1 : BaseField p) ⊗ₜ[ℚ] b j) := by
      rw [AlgebraInvolution.changeCoefficients_tmul, map_one]
      exact Module.Basis.baseChange_apply S b j
    rw [matrixPositionProjection, Module.Basis.constr_basis, hbase, hbj, hbase]
    let M := chartEquiv c.charts
    let z : BaseField p ⊗[ℚ] A := (1 : BaseField p) ⊗ₜ[ℚ] b j
    change C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p)
      (M.symm (fun w a b => if P a b then M z w a b else 0))) i k l =
      if P k l then C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) z) i k l
      else 0
    rw [C.extendsChart, C.extendsChart, Matrix.map_apply, Matrix.map_apply]
    have hmasked := M.apply_symm_apply
      (fun w a b => if P a b then M z w a b else 0)
    rw [show chartEquiv c.charts
      (M.symm (fun w a b => if P a b then M z w a b else 0)) = _ from hmasked]
    by_cases h : P k l
    · simp only [h, ite_true]
      rfl
    · simp only [h, ite_false]
      exact map_zero (C.placeEmbedding i)
  conv_lhs => rw [← bS.sum_repr x]
  simp only [map_sum, map_smul, GeometricChart.coordinatesOver_smul, Finset.sum_apply,
    Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, hb]
  by_cases h : P k l
  · simp only [h, ite_true]
    conv_rhs => rw [← bS.sum_repr x]
    simp only [map_sum, GeometricChart.coordinatesOver_smul, Finset.sum_apply,
      Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  · simp [h]

include C

theorem matrixPositionProjection_idempotent
    (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)
    (P : Fin n → Fin n → Prop) (x : S ⊗[ℚ] A) :
    matrixPositionProjection c f P (matrixPositionProjection c f P x) =
      matrixPositionProjection c f P x := by
  apply C.coordinatesOver_injective e
  funext i
  ext k l
  simp only [C.coordinatesOver_matrixPositionProjection f he]
  by_cases h : P k l <;> simp [h]

theorem matrixPositionProjection_involution (hn : 0 < n)
    (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)
    (P : Fin n → Fin n → Prop) (hP : ∀ k l, P l.rev k.rev ↔ P k l) (x : S ⊗[ℚ] A) :
    matrixPositionProjection c f P (σ.rationalInvolution.baseChange S x) =
      σ.rationalInvolution.baseChange S (matrixPositionProjection c f P x) := by
  apply C.coordinatesOver_injective e
  funext i
  ext k l
  simp only [C.coordinatesOver_matrixPositionProjection f he, C.coordinatesOver_involution e hn, hP]

theorem matrixPositionProjection_changeCoefficients
    {T : Type uT} [Field T] [Algebra ℚ T] {j : T →ₐ[ℚ] PadicAlgCl p}
    (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)
    (g : S →ₐ[ℚ] T) (hj : j.comp g = e)
    (P : Fin n → Fin n → Prop) (x : S ⊗[ℚ] A) :
    AlgebraInvolution.changeCoefficients g (matrixPositionProjection c f P x) =
      matrixPositionProjection c (g.comp f) P (AlgebraInvolution.changeCoefficients g x) := by
  have hcoord (z : S ⊗[ℚ] A) : C.coordinatesOver j (AlgebraInvolution.changeCoefficients g z) =
      C.coordinatesOver e z := by
    change C.coordinates (AlgebraInvolution.changeCoefficients j
      (AlgebraInvolution.changeCoefficients g z)) =
      C.coordinates (AlgebraInvolution.changeCoefficients e z)
    rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, hj]
  have hbase : j.comp (g.comp f) = baseEmbedding p := by
    rw [← AlgHom.comp_assoc, hj, he]
  apply C.coordinatesOver_injective j
  funext i
  ext k l
  rw [hcoord, C.coordinatesOver_matrixPositionProjection f he,
    C.coordinatesOver_matrixPositionProjection (g.comp f) hbase, hcoord]

end Langlands.Shimura.KottwitzLocal
