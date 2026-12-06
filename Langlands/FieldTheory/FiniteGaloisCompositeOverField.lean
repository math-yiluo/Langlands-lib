import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure

/-! # A finite Galois extension containing two Galois extensions of an intermediate field -/

universe u

set_option autoImplicit false

open IntermediateField

namespace Langlands.FieldTheory

/-- Two finite Galois extensions `K₁`, `K₂` of `k`, both containing an intermediate field `ℓ`,
embed over `ℓ` into one finite Galois extension `K₃` of `k`: there are algebra structures of
`k`, `ℓ`, `K₁` and `K₂` on `K₃` forming scalar towers. -/
theorem exists_finiteGalois_containing_over (k ℓ K₁ K₂ : Type u) [Field k] [Field ℓ] [Field K₁]
    [Field K₂] [Algebra k ℓ] [Algebra k K₁] [Algebra ℓ K₁] [IsScalarTower k ℓ K₁]
    [Algebra k K₂] [Algebra ℓ K₂] [IsScalarTower k ℓ K₂]
    [FiniteDimensional k K₁] [IsGalois k K₁] [FiniteDimensional k K₂] [IsGalois k K₂] :
    ∃ (K₃ : Type u) (_ : Field K₃) (_ : Algebra k K₃) (_ : Algebra ℓ K₃) (_ : Algebra K₁ K₃)
      (_ : Algebra K₂ K₃) (_ : IsScalarTower k ℓ K₃) (_ : IsScalarTower k K₁ K₃)
      (_ : IsScalarTower ℓ K₁ K₃) (_ : IsScalarTower k K₂ K₃) (_ : IsScalarTower ℓ K₂ K₃),
      FiniteDimensional k K₃ ∧ IsGalois k K₃ := by
  have : FiniteDimensional ℓ K₂ := Module.Finite.of_restrictScalars_finite k ℓ K₂
  let ψ₁ : K₁ →ₐ[k] AlgebraicClosure K₁ := IsScalarTower.toAlgHom k K₁ (AlgebraicClosure K₁)
  let φ₂ : K₂ →ₐ[ℓ] AlgebraicClosure K₁ := IsAlgClosed.lift
  let ψ₂ : K₂ →ₐ[k] AlgebraicClosure K₁ := φ₂.restrictScalars k
  let E₁ : IntermediateField k (AlgebraicClosure K₁) := ψ₁.fieldRange
  let E₂ : IntermediateField k (AlgebraicClosure K₁) := ψ₂.fieldRange
  have : FiniteDimensional k E₁ := (AlgEquiv.ofInjectiveField ψ₁).toLinearEquiv.finiteDimensional
  have : FiniteDimensional k E₂ := (AlgEquiv.ofInjectiveField ψ₂).toLinearEquiv.finiteDimensional
  have : Algebra.IsSeparable k E₁ := AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField ψ₁)
  have : Algebra.IsSeparable k E₂ := AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField ψ₂)
  let E : IntermediateField k (AlgebraicClosure K₁) := E₁ ⊔ E₂
  have : FiniteDimensional k (E₁ ⊔ E₂ : IntermediateField k (AlgebraicClosure K₁)) := inferInstance
  have : Algebra.IsSeparable k (E₁ ⊔ E₂ : IntermediateField k (AlgebraicClosure K₁)) :=
    inferInstance
  let K := normalClosure k E (AlgebraicClosure K₁)
  have h₁ : E₁ ≤ K := le_sup_left.trans (IntermediateField.le_normalClosure E)
  have h₂ : E₂ ≤ K := le_sup_right.trans (IntermediateField.le_normalClosure E)
  let ι₁ : K₁ →ₐ[k] K :=
    (IntermediateField.inclusion h₁).comp (AlgEquiv.ofInjectiveField ψ₁).toAlgHom
  let ι₂ : K₂ →ₐ[k] K :=
    (IntermediateField.inclusion h₂).comp (AlgEquiv.ofInjectiveField ψ₂).toAlgHom
  let ιℓ : ℓ →ₐ[k] K := ι₁.comp (IsScalarTower.toAlgHom k ℓ K₁)
  let : Algebra ℓ K := ιℓ.toRingHom.toAlgebra
  let : Algebra K₁ K := ι₁.toRingHom.toAlgebra
  let : Algebra K₂ K := ι₂.toRingHom.toAlgebra
  have t₁ : IsScalarTower k ℓ K := IsScalarTower.of_algebraMap_eq fun x => (ιℓ.commutes x).symm
  have t₂ : IsScalarTower k K₁ K := IsScalarTower.of_algebraMap_eq fun x => (ι₁.commutes x).symm
  have t₃ : IsScalarTower ℓ K₁ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have t₄ : IsScalarTower k K₂ K := IsScalarTower.of_algebraMap_eq fun x => (ι₂.commutes x).symm
  have t₅ : IsScalarTower ℓ K₂ K := IsScalarTower.of_algebraMap_eq fun x => by
    apply Subtype.ext
    change algebraMap K₁ (AlgebraicClosure K₁) (algebraMap ℓ K₁ x) = φ₂ (algebraMap ℓ K₂ x)
    rw [φ₂.commutes, ← IsScalarTower.algebraMap_apply]
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, t₁, t₂, t₃,
    t₄, t₅, normalClosure.is_finiteDimensional k E (AlgebraicClosure K₁),
    IsGalois.normalClosure_of_isSeparable k E (AlgebraicClosure K₁)⟩

end Langlands.FieldTheory
