import Langlands.BaseChange.Unitary.FrobeniusCompletionTopology
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedLocalField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Comparison of a quadratic datum factor with the unramified Frobenius extension. -/

noncomputable section

set_option autoImplicit false

open IsLocalRing ValuativeRel
open scoped WithZero
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField

namespace Langlands.BaseChange.Unitary

private theorem exp_neg_one_lt_one : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  decide

private theorem maximalIdeal_eq_span_discreteValuation {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) {A : ValuationSubring K}
    (hA : ∀ x, x ∈ A ↔ v x ≤ 1) (π : A) (hπ : v (π : K) = WithZero.exp (-1)) :
    maximalIdeal A = Ideal.span {π} := by
  have hInt : v.Integers A :=
    ⟨Subtype.val_injective, fun x => (hA x).mp x.2, fun {x} hx => ⟨⟨x, (hA x).mpr hx⟩, rfl⟩⟩
  have hmem (x : A) : x ∈ maximalIdeal A ↔ v (x : K) < 1 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hInt.isUnit_iff_valuation_eq_one]
    exact ⟨fun h => lt_of_le_of_ne (hInt.map_le_one x) h, ne_of_lt⟩
  apply le_antisymm ?_ ((maximalIdeal A).span_singleton_le_iff_mem.mpr
    ((hmem π).mpr (hπ ▸ exp_neg_one_lt_one)))
  intro x hx
  have hvx := (hmem x).mp hx
  have hle : v (x : K) ≤ WithZero.exp (-1) := by
    by_cases h : v (x : K) = 0
    · rw [h]
      exact zero_le
    rw [← WithZero.exp_log h] at hvx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hvx
    rw [WithZero.exp_le_exp]
    omega
  have hπ0 : (π : K) ≠ 0 := v.ne_zero_iff.mp (by rw [hπ]; simp)
  have hdiv : v ((x : K) / π) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hπ0)), hπ]
    exact hle
  rw [Ideal.mem_span_singleton]
  refine ⟨⟨(x : K) / π, (hA _).mpr hdiv⟩, Subtype.ext ?_⟩
  change (x : K) = π * ((x : K) / π)
  exact (mul_div_cancel₀ _ hπ0).symm

section Unramified

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F
local instance : Finite (ResidueField (baseIntegers F)) := localResidue_finite F

private theorem finite_inertia_isCyclic (A : IntermediateField F (SeparableClosure F))
    [FiniteDimensional F A] [IsGalois F A] (hA : A ≤ inertiaFixedField F) :
    IsCyclic (A ≃ₐ[F] A) := by
  let A' := IntermediateField.restrict hA
  let e : A ≃ₐ[F] A' := IntermediateField.restrictAlgEquiv hA
  let : FiniteDimensional F A' := FiniteDimensional.of_injective
    e.symm.toLinearMap e.symm.injective
  let : IsGalois F A' := IsGalois.of_algEquiv e
  let φ := (exists_fixedField_arithmeticFrobenius F).choose
  let r : (inertiaFixedField F ≃ₐ[F] inertiaFixedField F) →* (A' ≃ₐ[F] A') :=
    AlgEquiv.restrictNormalHom A'
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨e.symm.autCongr (r φ), eq_top_iff.mpr fun σ _ => ?_⟩
  obtain ⟨σ', hσ'⟩ := (AlgEquiv.restrictNormalHom_surjective (F := F)
    (K₁ := ↥A') (inertiaFixedField F)) (e.autCongr σ)
  obtain ⟨n, hn⟩ := (exists_fixedField_arithmeticFrobenius F).choose_spec.1 A'
    (by infer_instance) σ'
  rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv,
    map_zpow, hσ', inv_mul_eq_one] at hn
  refine ⟨n, ?_⟩
  change (e.symm.autCongr (r φ)) ^ n = σ
  rw [← map_zpow]
  change e.autCongr σ = r φ ^ n at hn
  rw [← hn]
  exact (e.autCongr).symm_apply_apply σ

/-- In the separable closure, the finite unramified intermediate field is
determined by its degree. -/
theorem finiteUnramified_eq_of_finrank
    (E E' : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E]
    [FiniteDimensional F E'] (hE : ArithmeticUnramified F E)
    (hE' : ArithmeticUnramified F E') (hd : Module.finrank F E = Module.finrank F E') :
    E = E' := by
  let A := IntermediateField.normalClosure F ↥(E ⊔ E') (SeparableClosure F)
  let : FiniteDimensional F A := normalClosure.is_finiteDimensional F ↥(E ⊔ E') _
  let : IsGalois F A := IsGalois.normalClosure F ↥(E ⊔ E') _
  have hA : A ≤ inertiaFixedField F := IntermediateField.normalClosure_le_iff_of_normal.mpr
    (sup_le ((finiteUnramifiedMaximality F E).mpr hE)
      ((finiteUnramifiedMaximality F E').mpr hE'))
  let : IsCyclic (A ≃ₐ[F] A) := finite_inertia_isCyclic F A hA
  have h₁ : E ≤ A := le_sup_left.trans (IntermediateField.le_normalClosure (E ⊔ E'))
  have h₂ : E' ≤ A := le_sup_right.trans (IntermediateField.le_normalClosure (E ⊔ E'))
  let B₁ := IntermediateField.restrict h₁
  let B₂ := IntermediateField.restrict h₂
  have h : B₁.fixingSubgroup = B₂.fixingSubgroup := by
    apply IsCyclic.subgroup_eq_iff_index_eq.mpr
    rw [← B₁.finrank_eq_fixingSubgroup_index, ← B₂.finrank_eq_fixingSubgroup_index,
      ← (IntermediateField.restrictAlgEquiv h₁).toLinearEquiv.finrank_eq,
      ← (IntermediateField.restrictAlgEquiv h₂).toLinearEquiv.finrank_eq, hd]
  have h' := congrArg IntermediateField.fixedField h
  rw [IsGalois.fixedField_fixingSubgroup, IsGalois.fixedField_fixingSubgroup] at h'
  simpa only [B₁, B₂, IntermediateField.lift_restrict] using congrArg IntermediateField.lift h'

variable (B : Type*) [Field B] [TopologicalSpace B] [ValuativeRel B]
  [IsNonarchimedeanLocalField B] [CharZero F] [Algebra F B] [FiniteDimensional F B]

/-- A degree-finite field with a compatible normalized valuation embeds
unramifiedly in the separable closure of the base. -/
theorem exists_arithmeticUnramified_algEquiv (hi : Continuous (algebraMap F B))
    (hval : ∀ x : F, (LocalFieldData.ofInstances B).discreteValuation (algebraMap F B x) =
      (LocalFieldData.ofInstances F).discreteValuation x) :
    ∃ (E : IntermediateField F (SeparableClosure F)) (_e : B ≃ₐ[F] E),
      ArithmeticUnramified F E := by
  let f : B →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let E := f.fieldRange
  let e : B ≃ₐ[F] E := f.equivFieldRange
  let : FiniteDimensional F E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let : NontriviallyNormedField E := FiniteExtension.normedField F E
  let : NormedAlgebra F E := FiniteExtension.normedAlgebra F E
  let : ValuativeRel E := FiniteExtension.valuativeRel F E
  let : IsNonarchimedeanLocalField E := FiniteExtension.isLocalField F E
  let : ContinuousSMul F B := continuousSMul_of_algebraMap F B hi
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  let vF := (LocalFieldData.ofInstances F).discreteValuation
  let vE := (LocalFieldData.ofInstances E).discreteValuation
  let : vF.Compatible := discreteValuation_compatible F
  let : vE.Compatible := discreteValuation_compatible E
  have hF (x : F) : x ∈ baseIntegers F ↔ vF x ≤ 1 := by
    change x ∈ (NormedField.valuation (K := F)).integer ↔ _
    rw [localNormedField_integer F]
    exact ((valuation F).vle_one_iff).symm.trans (vF.vle_one_iff)
  have hE (x : E) : x ∈ extensionIntegers F E ↔ vE x ≤ 1 := by
    let : (spectralValuation F E).Compatible := Valuation.Compatible.ofValuation _
    exact ((spectralValuation F E).vle_one_iff).symm.trans (vE.vle_one_iff)
  let π := (LocalFieldData.ofInstances F).uniformizer
  have hπ : vF π = WithZero.exp (-1) := (LocalFieldData.ofInstances F).discreteValuation_uniformizer
  let π₀ : baseIntegers F := ⟨π, (hF π).mpr (hπ ▸ exp_neg_one_lt_one.le)⟩
  let π₁ := algebraMap (baseIntegers F) (extensionIntegers F E) π₀
  have hπ₁ : vE (π₁ : E) = WithZero.exp (-1) := by
    change vE (algebraMap F E π) = WithZero.exp (-1)
    rw [← e.commutes]
    exact (normalizedMultiplicativeValuation_map e.toRingEquiv he he' (algebraMap F B π)).trans
      ((hval π).trans hπ)
  refine ⟨E, e, ?_, ?_⟩
  · rw [maximalIdeal_eq_span_discreteValuation vF hF π₀ hπ, Ideal.map_span,
      Set.image_singleton, maximalIdeal_eq_span_discreteValuation vE hE π₁ hπ₁]
  · infer_instance

end Unramified

end Langlands.BaseChange.Unitary
