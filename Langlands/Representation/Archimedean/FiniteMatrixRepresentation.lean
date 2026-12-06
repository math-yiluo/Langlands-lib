import Langlands.Representation.Archimedean.FiniteLieTensor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

/-! # Finite-dimensional matrix representations and their differentials -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.Archimedean.BGChase
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ

/-- A finite-dimensional representation of the invertible matrices with
its Lie action, specified on curves by entrywise derivatives. -/
structure FiniteMatrixRepresentation (n : ℕ) where
  Space : Type
  [addCommGroup : AddCommGroup Space]
  [module : Module ℂ Space]
  [finiteDimensional : FiniteDimensional ℂ Space]
  group : Representation ℂ (Mat n)ˣ Space
  lie : (Mat n) →ₗ⁅ℂ⁆ Module.End ℂ Space
  continuous_coeff (v : Space) (ℓ : Space →ₗ[ℂ] ℂ) :
    Continuous fun g => ℓ (group g v)
  derivative_coeff (γ : ℝ → (Mat n)ˣ) (X : Mat n) (h₀ : γ 0 = 1)
    (hγ : ∀ i j, HasDerivAt (fun t => (γ t : Mat n) i j) (X i j) 0)
    (hγinv : ∀ i j, HasDerivAt (fun t => (↑((γ t)⁻¹) : Mat n) i j) (-X i j) 0)
    (v : Space) (ℓ : Space →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (group (γ t) v)) (ℓ (lie X v)) 0

attribute [instance] FiniteMatrixRepresentation.addCommGroup FiniteMatrixRepresentation.module
  FiniteMatrixRepresentation.finiteDimensional

namespace FiniteMatrixRepresentation

variable {n : ℕ}

private theorem continuous_mulVec_coeff {X : Type*} [TopologicalSpace X]
    {A : X → Mat n} (hA : ∀ i j, Continuous fun x => A x i j)
    (v : Fin n → ℂ) (ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    Continuous fun x => ℓ (A x *ᵥ v) := by
  apply ℓ.toContinuousLinearMap.continuous.comp
  apply continuous_pi
  intro i
  change Continuous fun x => ∑ j, A x i j * v j
  exact continuous_finsetSum _ fun j _ => (hA i j).mul continuous_const

private theorem hasDerivAt_mulVec_coeff
    {A : ℝ → Mat n} {B : Mat n} (hA : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0)
    (v : Fin n → ℂ) (ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (A t *ᵥ v)) (ℓ (B *ᵥ v)) 0 := by
  apply (ℓ.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun t => ∑ j, A t i j * v j) (∑ j, B i j * v j) 0
  exact HasDerivAt.fun_sum fun j _ => (hA i j).mul_const (v j)

private def inverseTranspose : (Mat n)ˣ →* (Mat n) where
  toFun g := ((g⁻¹ : (Mat n)ˣ) : Mat n)ᵀ
  map_one' := by simp
  map_mul' g h := by simp [mul_inv_rev, Matrix.transpose_mul]

private def negTranspose : (Mat n) →ₗ⁅ℂ⁆ (Mat n) where
  toFun X := -Xᵀ
  map_add' X Y := by simp [add_comm]
  map_smul' c X := by simp
  map_lie' {X Y} := by
    simp only [Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul, neg_sub,
      neg_mul, mul_neg, neg_neg]

private def columnAlg (n : ℕ) : (Mat n) →ₐ[ℂ] Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom

/-- The natural action on column vectors. -/
def natural (n : ℕ) : FiniteMatrixRepresentation n where
  Space := Fin n → ℂ
  group := (columnAlg n).toMonoidHom.comp (Units.coeHom (Mat n))
  lie := (columnAlg n).toLieHom
  continuous_coeff v ℓ :=
    continuous_mulVec_coeff (fun i j => Units.continuous_val.matrix_elem i j) v ℓ
  derivative_coeff _ _ _ hγ _ v ℓ := hasDerivAt_mulVec_coeff hγ v ℓ

/-- The contragredient column action by the inverse transpose. -/
def contragredient (n : ℕ) : FiniteMatrixRepresentation n where
  Space := Fin n → ℂ
  group := (columnAlg n).toMonoidHom.comp inverseTranspose
  lie := (columnAlg n).toLieHom.comp negTranspose
  continuous_coeff v ℓ :=
    continuous_mulVec_coeff (fun i j => Units.continuous_coe_inv.matrix_elem j i) v ℓ
  derivative_coeff _ _ _ _ hγinv v ℓ := hasDerivAt_mulVec_coeff (fun i j => hγinv j i) v ℓ

theorem natural_group (g : (Mat n)ˣ) (v : Fin n → ℂ) :
    (natural n).group g v = (g : Mat n) *ᵥ v := rfl

theorem natural_lie (X : Mat n) (v : Fin n → ℂ) :
    (natural n).lie X v = X *ᵥ v := rfl

theorem contragredient_group (g : (Mat n)ˣ) (v : Fin n → ℂ) :
    (contragredient n).group g v = (↑g⁻¹ : Mat n)ᵀ *ᵥ v := rfl

theorem contragredient_lie (X : Mat n) (v : Fin n → ℂ) :
    (contragredient n).lie X v = (-Xᵀ) *ᵥ v := rfl

/-- The one-dimensional trivial representation. -/
def trivial (n : ℕ) : FiniteMatrixRepresentation n where
  Space := ℂ
  group := Representation.trivial ℂ (Mat n)ˣ ℂ
  lie := 0
  continuous_coeff v ℓ := by simpa only [Representation.trivial_apply] using continuous_const
  derivative_coeff _ _ _ _ _ v ℓ := by
    simpa only [Representation.trivial_apply, zero_apply, LinearMap.zero_apply, map_zero]
      using hasDerivAt_const (0 : ℝ) (ℓ v)

/-- Tensor product of finite-dimensional matrix representations. -/
def tensor (A B : FiniteMatrixRepresentation n) : FiniteMatrixRepresentation n where
  Space := A.Space ⊗[ℂ] B.Space
  group := A.group.tprod B.group
  lie := tensorLie A.lie B.lie
  continuous_coeff v ℓ := by
    induction v using TensorProduct.inductionOn with
    | tmul a b =>
      let P := ((TensorProduct.mk ℂ A.Space B.Space).compr₂ ℓ).flip
      exact continuous_scalar_bilinear P (B.continuous_coeff b) (A.continuous_coeff a)
    | add x y hx hy =>
      simp only [map_add]
      exact hx.add hy
  derivative_coeff γ X h₀ hγ hγinv v ℓ := by
    induction v using TensorProduct.inductionOn with
    | tmul a b =>
      let P := ((TensorProduct.mk ℂ A.Space B.Space).compr₂ ℓ).flip
      have h := hasDerivAt_scalar_bilinear P
        (B.derivative_coeff γ X h₀ hγ hγinv b) (A.derivative_coeff γ X h₀ hγ hγinv a)
      simp only [P, LinearMap.flip_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
        h₀, map_one, Module.End.one_apply] at h
      rw [tensorLie_tmul, map_add, add_comm]
      exact h
    | add x y hx hy =>
      simpa only [map_add] using hx.fun_add hy

theorem tensor_group_tmul (A B : FiniteMatrixRepresentation n) (g : (Mat n)ˣ)
    (v : A.Space) (w : B.Space) :
    (A.tensor B).group g (v ⊗ₜ[ℂ] w) = A.group g v ⊗ₜ[ℂ] B.group g w := rfl

theorem tensor_lie_tmul (A B : FiniteMatrixRepresentation n) (X : Mat n)
    (v : A.Space) (w : B.Space) :
    (A.tensor B).lie X (v ⊗ₜ[ℂ] w) = A.lie X v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] B.lie X w := rfl

end FiniteMatrixRepresentation

end Langlands.Archimedean
