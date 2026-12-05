import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure

/-! # A finite Galois extension containing two given finite separable extensions -/

universe u

set_option autoImplicit false

open IntermediateField

namespace Langlands.FieldTheory

/-- Two finite separable extensions of `k` embed, compatibly with `k`, into one finite
Galois extension of `k`. -/
theorem exists_finiteGalois_containing (k ℓ K₀ : Type u) [Field k] [Field ℓ] [Field K₀]
    [Algebra k ℓ] [Algebra k K₀] [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
    [FiniteDimensional k K₀] [Algebra.IsSeparable k K₀] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : Algebra ℓ K) (_ : Algebra K₀ K)
      (_ : IsScalarTower k ℓ K) (_ : IsScalarTower k K₀ K),
      FiniteDimensional k K ∧ IsGalois k K := by
  let Ω := AlgebraicClosure ℓ
  have : Algebra.IsAlgebraic k ℓ := inferInstance
  have : Algebra.IsAlgebraic k Ω := Algebra.IsAlgebraic.trans k ℓ Ω
  have : IsAlgClosure k Ω := ⟨inferInstance, inferInstance⟩
  let ψ : ℓ →ₐ[k] Ω := IsScalarTower.toAlgHom k ℓ Ω
  let φ : K₀ →ₐ[k] Ω := IsAlgClosed.lift
  let E₁ : IntermediateField k Ω := ψ.fieldRange
  let E₂ : IntermediateField k Ω := φ.fieldRange
  have : FiniteDimensional k E₁ := (AlgEquiv.ofInjectiveField ψ).toLinearEquiv.finiteDimensional
  have : FiniteDimensional k E₂ := (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finiteDimensional
  have : Algebra.IsSeparable k E₁ := AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField ψ)
  have : Algebra.IsSeparable k E₂ := AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField φ)
  let E : IntermediateField k Ω := E₁ ⊔ E₂
  have : FiniteDimensional k (E₁ ⊔ E₂ : IntermediateField k Ω) := inferInstance
  have : Algebra.IsSeparable k (E₁ ⊔ E₂ : IntermediateField k Ω) := inferInstance
  let K := normalClosure k E Ω
  have h₁ : E₁ ≤ K := le_sup_left.trans (IntermediateField.le_normalClosure E)
  have h₂ : E₂ ≤ K := le_sup_right.trans (IntermediateField.le_normalClosure E)
  let ι₁ : ℓ →ₐ[k] K := (IntermediateField.inclusion h₁).comp (AlgEquiv.ofInjectiveField ψ).toAlgHom
  let ι₂ : K₀ →ₐ[k] K := (IntermediateField.inclusion h₂).comp (AlgEquiv.ofInjectiveField φ).toAlgHom
  let : Algebra ℓ K := ι₁.toRingHom.toAlgebra
  let : Algebra K₀ K := ι₂.toRingHom.toAlgebra
  have t₁ : IsScalarTower k ℓ K := IsScalarTower.of_algebraMap_eq fun x => (ι₁.commutes x).symm
  have t₂ : IsScalarTower k K₀ K := IsScalarTower.of_algebraMap_eq fun x => (ι₂.commutes x).symm
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, t₁, t₂,
    normalClosure.is_finiteDimensional k E Ω, IsGalois.normalClosure_of_isSeparable k E Ω⟩

end Langlands.FieldTheory
