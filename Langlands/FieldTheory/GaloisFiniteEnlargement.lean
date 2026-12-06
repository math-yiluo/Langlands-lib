import Langlands.FieldTheory.FiniteGaloisCompositeTower
import Mathlib.FieldTheory.PrimitiveElement

/-! # Finite enlargement of a Galois extension -/

universe u

open IntermediateField

set_option autoImplicit false

namespace Langlands.FieldTheory

/-- A Galois extension `K/k` has a finite enlargement, still Galois over `k`, containing a
given finite separable extension of `K` and an embedded finite separable extension of `k`.
The embeddings agree over the specified common intermediate field `ℓ`. -/
theorem exists_galois_finite_enlargement
    (k ℓ K K₀ K₁ : Type u) [Field k] [Field ℓ] [Field K] [Field K₀] [Field K₁]
    [Algebra k ℓ]
    [Algebra k K] [IsGalois k K]
    [Algebra k K₀] [FiniteDimensional k K₀] [Algebra.IsSeparable k K₀]
    [Algebra ℓ K₀] [IsScalarTower k ℓ K₀] [Algebra.IsAlgebraic ℓ K₀]
    [Algebra k K₁] [Algebra K K₁] [IsScalarTower k K K₁]
    [Algebra ℓ K₁] [IsScalarTower k ℓ K₁]
    [FiniteDimensional K K₁] [Algebra.IsSeparable K K₁] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra ℓ E) (_ : Algebra K E)
      (_ : Algebra K₀ E) (_ : Algebra K₁ E) (_ : IsScalarTower k K E)
      (_ : IsScalarTower k K₀ E) (_ : IsScalarTower K K₁ E)
      (_ : IsScalarTower k ℓ E) (_ : IsScalarTower ℓ K₀ E) (_ : IsScalarTower ℓ K₁ E),
      IsGalois k E ∧ FiniteDimensional K E := by
  let Ω := AlgebraicClosure K₁
  let : Algebra.IsAlgebraic k K₁ := Algebra.IsAlgebraic.trans k K K₁
  let : Algebra.IsAlgebraic k Ω := Algebra.IsAlgebraic.trans k K₁ Ω
  let : IsAlgClosure k Ω := ⟨inferInstance, inferInstance⟩
  let : Algebra.IsSeparable k K₁ := Algebra.IsSeparable.trans k K K₁
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K K₁
  let ρ₀ℓ : K₀ →ₐ[ℓ] Ω := IsAlgClosed.lift
  let ρ₀ : K₀ →ₐ[k] Ω := ρ₀ℓ.restrictScalars k
  let ρ₁ : K₁ →ₐ[K] Ω := IsScalarTower.toAlgHom K K₁ Ω
  let D := ρ₀.fieldRange ⊔ adjoin k ({ρ₁ x} : Set Ω)
  let M := normalClosure k D Ω
  let E := adjoin K (M : Set Ω)
  have : FiniteDimensional k ρ₀.fieldRange := ρ₀.equivFieldRange.toLinearEquiv.finiteDimensional
  have : Algebra.IsSeparable k ρ₀.fieldRange := AlgEquiv.Algebra.isSeparable ρ₀.equivFieldRange
  have : Algebra.IsSeparable k (adjoin k ({ρ₁ x} : Set Ω)) := by
    rw [isSeparable_adjoin_simple_iff_isSeparable]
    let ρ₁' := IsScalarTower.toAlgHom k K₁ Ω
    change IsSeparable k (ρ₁' x)
    rw [IsSeparable, minpoly.algHom_eq ρ₁' ρ₁'.injective]
    exact Algebra.IsSeparable.isSeparable k x
  have : FiniteDimensional k M := normalClosure.is_finiteDimensional k D Ω
  have : IsGalois k M := IsGalois.normalClosure_of_isSeparable k D Ω
  have h₀ : ρ₀.fieldRange ≤ M := le_sup_left.trans D.le_normalClosure
  have hxM : ρ₁ x ∈ M := by
    have hRight : adjoin k ({ρ₁ x} : Set Ω) ≤ D := le_sup_right
    exact D.le_normalClosure (hRight (subset_adjoin k _ (Set.mem_singleton _)))
  have h₁ : ρ₁.fieldRange ≤ E := by
    rw [show ρ₁.fieldRange = adjoin K ({ρ₁ x} : Set Ω) by
      rw [← Set.image_singleton, ← adjoin_map, hx, ← AlgHom.fieldRange_eq_map]]
    exact adjoin_le_iff.2 (Set.singleton_subset_iff.2 (subset_adjoin K _ hxM))
  let ι₀ : K₀ →ₐ[k] (E.restrictScalars k : IntermediateField k Ω) :=
    ρ₀.codRestrict (E.restrictScalars k).toSubalgebra (fun y =>
      subset_adjoin K _ (h₀ ⟨y, rfl⟩))
  let ι₁ : K₁ →ₐ[K] E := ρ₁.codRestrict E.toSubalgebra (fun y => h₁ ⟨y, rfl⟩)
  let : Algebra K₀ E := ι₀.toAlgebra
  let : Algebra K₁ E := ι₁.toAlgebra
  have hTower₀ : IsScalarTower k K₀ E := IsScalarTower.of_algebraMap_eq fun y =>
    (ι₀.commutes y).symm
  have hTower₁ : IsScalarTower K K₁ E := IsScalarTower.of_algebraMap_eq fun y =>
    (ι₁.commutes y).symm
  let : Algebra ℓ E := Algebra.compHom E (algebraMap ℓ K₁)
  let hTowerℓ₁ : IsScalarTower ℓ K₁ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let hTowerℓ₀ : IsScalarTower ℓ K₀ E := IsScalarTower.of_algebraMap_eq <| by
    intro y
    apply Subtype.ext
    change ρ₁ (algebraMap ℓ K₁ y) = ρ₀ℓ (algebraMap ℓ K₀ y)
    rw [ρ₀ℓ.commutes]
    change algebraMap K₁ Ω (algebraMap ℓ K₁ y) = algebraMap ℓ Ω y
    exact (IsScalarTower.algebraMap_apply ℓ K₁ Ω y).symm
  have hTowerℓ : IsScalarTower k ℓ E := IsScalarTower.of_algebraMap_eq <| by
    intro y
    apply Subtype.ext
    change algebraMap k Ω y =
      algebraMap K₁ Ω (algebraMap ℓ K₁ (algebraMap k ℓ y))
    rw [← IsScalarTower.algebraMap_apply k ℓ K₁, ← IsScalarTower.algebraMap_apply k K₁ Ω]
  let ρ : K →ₐ[k] Ω := IsScalarTower.toAlgHom k K Ω
  have : IsGalois k ρ.fieldRange := ρ.equivFieldRange.transfer_galois.mp inferInstance
  have hE : E.restrictScalars k = ρ.fieldRange ⊔ M := by
    change (adjoin K (M : Set Ω)).restrictScalars k = _
    rw [restrictScalars_adjoin_of_algEquiv ρ.equivFieldRange (by rfl),
      restrictScalars_adjoin_eq_sup, adjoin_self]
  have hGal : IsGalois k E := by
    change IsGalois k (E.restrictScalars k : IntermediateField k Ω)
    rw [hE]
    exact { to_isSeparable := inferInstance, to_normal := inferInstance }
  have hFin : FiniteDimensional K E := by
    obtain ⟨t, ht⟩ := Field.exists_primitive_element k M
    have htΩ : adjoin k ({t.val} : Set Ω) = M := by
      rw [← lift_adjoin_simple (F := k) M t, ht, lift_top]
    have htE : E = adjoin K ({t.val} : Set Ω) := by
      apply le_antisymm
      · have hAdjoin : adjoin k ({t.val} : Set Ω) ≤
            (adjoin K ({t.val} : Set Ω)).restrictScalars k :=
          adjoin_le_iff.mpr (subset_adjoin K _)
        exact adjoin_le_iff.mpr (htΩ.ge.trans hAdjoin)
      · exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin K _ t.property))
    rw [htE]
    let : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K K₁ Ω
    infer_instance
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hTower₀, hTower₁, hTowerℓ, hTowerℓ₀, hTowerℓ₁, hGal, hFin⟩

end Langlands.FieldTheory
