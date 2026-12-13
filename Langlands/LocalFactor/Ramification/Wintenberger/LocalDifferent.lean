import FontaineWintenberger.Ramification.Different.Subextension
import FontaineWintenberger.Ramification.Different.TraceIdeal
import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Langlands.CommutativeAlgebra.TameDifferent
import Langlands.LocalFactor.Ramification.LocalGalois
import Langlands.LocalField.SuppliedPadicExtension

/-! # Different and inertia for a tower of local fields -/

noncomputable section

open IsLocalRing Module ValuativeRel
open scoped Langlands.ClassFieldTheory.Local BigOperators

namespace Langlands.Ramification.Local

open Langlands.ClassFieldTheory.Local

universe uK uE uL uA uV

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  {E : Type uE} [Field E] [Algebra K E]
  {L : Type uL} [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
  (T : LocalField.TopologicalData K L)

local notation "G" => L ≃ₐ[K] L
local notation "J" => L ≃ₐ[E] L
local notation "φ" => AlgEquiv.restrictScalarsHom (S := E) (A := L) K
local notation "H" => MonoidHom.range φ
local notation "Gᵢ" i:arg => lowerRamificationGroup T K i
local notation "Jᵢ" i:arg => lowerRamificationGroup T E i

theorem lower_comap_restrictScalars (i : ℕ) : (Gᵢ i).comap φ = Jᵢ i := by
  ext σ
  rfl

private theorem card_range_inf_lower (i : ℕ) :
    Nat.card ↥(H ⊓ Gᵢ i) = Nat.card (Jᵢ i) := by
  rw [← Subgroup.map_comap_eq, lower_comap_restrictScalars T]
  exact (Nat.card_congr ((Jᵢ i).equivMapOfInjective φ
    (AlgEquiv.restrictScalarsHom_injective K)).toEquiv).symm

private theorem intrinsicLower_eq_local (i : ℕ) :
    letI := integerAction T K
    FontaineWintenberger.lowerRamificationGroup G (maximalIdeal T.Integers) (i : ℤ)
      = Gᵢ i := by
  let := integerAction T K
  ext σ
  rw [FontaineWintenberger.mem_lowerRamificationGroup_iff, mem_lowerRamificationGroup]
  have hi : ((i : ℤ) + 1).toNat = i + 1 := by omega
  rw [hi]
  rfl

section Arithmetic

variable [IsNonarchimedeanLocalField K] [FiniteDimensional K E]
  [FiniteDimensional K L] [IsGalois K L]
  (S : LocalField.TopologicalData K E)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private theorem suppliedIntegers_henselian (F : Type*) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] : HenselianLocalRing 𝒪[F] := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup («G» := F)
  exact ⟨fun f hf a ha hder =>
    HenselianRing.is_henselian f hf a ha (hder.map (Ideal.Quotient.mk (maximalIdeal 𝒪[F])))⟩

theorem finite_local_different_and_inertia (N : ℕ) (hN : Gᵢ N = ⊥) :
    letI := S.topology
    letI := S.valuativeRel
    letI := S.valuativeExtension
    letI := S.localField
    ∃ δ : ℕ,
      differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ ∧
      (Nat.card (Jᵢ 0) : ℚ) * δ =
        ∑ i ∈ Finset.range N, ((Nat.card (Gᵢ i) : ℚ) - Nat.card (Jᵢ i)) ∧
      (Nat.card (Gᵢ 0) : ℚ) / Nat.card (Jᵢ 0) = localRamificationFactor K E := by
  classical
  let := S.topology
  let := S.valuativeRel
  let := S.valuativeExtension
  let := S.moduleTopology
  let := S.localField
  let := T.topology
  let := T.valuativeRel
  let := T.valuativeExtension
  let := T.moduleTopology
  let := T.localField
  have hKE : Continuous (algebraMap K E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap K E)
  have hKL : Continuous (algebraMap K L) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap K L)
  have hEL : Continuous (algebraMap E L) :=
    IsModuleTopology.continuous_of_linearMap (IsScalarTower.toAlgHom K E L).toLinearMap
  let := LocalField.valuativeExtension_of_continuous hEL
  let : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite K E L
  let := localIntegerAlgebra_finite K E hKE
  let := localIntegerAlgebra_finite K L hKL
  let := localIntegerAlgebra_finite E L hEL
  let : IsScalarTower 𝒪[K] S.Integers T.Integers :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext
      (IsScalarTower.algebraMap_apply K E L x.val)
  let : HenselianLocalRing T.Integers := suppliedIntegers_henselian L
  let : IsFractionRing 𝒪[K] K := (Valuation.integer.integers (valuation K)).isFractionRing
  let : IsFractionRing S.Integers E := (Valuation.integer.integers (valuation E)).isFractionRing
  let : IsFractionRing T.Integers L := (Valuation.integer.integers (valuation L)).isFractionRing
  let : Algebra.IsSeparable (FractionRing 𝒪[K]) (FractionRing T.Integers) :=
    Langlands.CommutativeAlgebra.TameDifferent.isSeparable_fractionRing 𝒪[K] K L
  let : Algebra.IsSeparable (FractionRing 𝒪[K]) (FractionRing S.Integers) :=
    Algebra.isSeparable_tower_bot_of_isSeparable
      (FractionRing 𝒪[K]) (FractionRing S.Integers) (FractionRing T.Integers)
  let := integerAction T K
  let := integerAction T E
  let : SMulDistribClass G T.Integers L :=
    ⟨fun σ x z => map_mul σ (x : L) z⟩
  let : SMulDistribClass J T.Integers L :=
    ⟨fun σ x z => map_mul σ (x : L) z⟩
  let : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  let : IsGaloisGroup G 𝒪[K] T.Integers := IsGaloisGroup.of_isFractionRing G 𝒪[K] T.Integers K L
  let : IsGaloisGroup J S.Integers T.Integers :=
    IsGaloisGroup.of_isFractionRing J S.Integers T.Integers E L
  let eφ : J ≃* H := MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K)
  let : IsGaloisGroup H S.Integers T.Integers :=
    IsGaloisGroup.of_mulEquiv eφ.symm
      (fun h x => Subtype.ext (congrArg (fun z : G => z (x : L))
        (congrArg Subtype.val (eφ.apply_symm_apply h))))
  have hlower_zero :
      FontaineWintenberger.lowerRamificationGroup G (maximalIdeal T.Integers) 0 = Gᵢ 0 := by
    simpa only [Nat.cast_zero] using intrinsicLower_eq_local T 0
  let δ := (emultiplicity (maximalIdeal S.Integers) (differentIdeal 𝒪[K] S.Integers)).toNat
  refine ⟨δ, FontaineWintenberger.ideal_eq_pow_emultiplicity _ _ differentIdeal_ne_bot, ?_, ?_⟩
  · have h := FontaineWintenberger.subextension_different_order_mul_inertia_eq_lower_sum
      𝒪[K] S.Integers T.Integers G H
      ((intrinsicLower_eq_local T N).trans hN)
    simp only [hlower_zero, intrinsicLower_eq_local T, card_range_inf_lower T] at h
    exact_mod_cast h
  · have h := FontaineWintenberger.card_inertia_div_card_subgroup_inertia
      𝒪[K] S.Integers T.Integers G H
    have hdeg := FontaineWintenberger.local_ramificationIdx_mul_residueDegree_eq_finrank
      𝒪[K] S.Integers K E
    rw [← localRamificationFactor_mul_residueDegree K E hKE] at hdeg
    have he : (maximalIdeal S.Integers).ramificationIdx 𝒪[K] = localRamificationFactor K E :=
      Nat.eq_of_mul_eq_mul_right
        (Module.finrank_pos : 0 < localResidueDegree K E) hdeg
    rw [hlower_zero, card_range_inf_lower T 0, he] at h
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_div, Rat.cast_natCast] using h

end Arithmetic

end Langlands.Ramification.Local
