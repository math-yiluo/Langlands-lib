import FontaineWintenberger.Ramification.Different.Subextension
import FontaineWintenberger.Ramification.Different.TraceIdeal
import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Langlands.CommutativeAlgebra.TameDifferent
import Langlands.LocalFactor.Ramification.InductionProof
import Langlands.LocalFactor.Ramification.LocalGalois
import Langlands.LocalField.SuppliedPadicExtension
import Langlands.LocalFactor.Ramification.LocalConductorInductionStatement

/-!
# Proof of finite conductor induction over local fields of positive characteristic

This module proves `PositiveCharFiniteConductorInductionStatement`. Write `G = Gal(L/K)` and
`H = Gal(L/E)`, both acting on the integer ring `T.Integers` of `L`, and regard `H` as a
subgroup of `G` through restriction of scalars. The lower groups of `H` are the preimages of
those of `G` (Serre, *Local Fields*, IV §1, Proposition 2).

The different exponent `δ` of `E/K` and the inertia ratio `|G_0| / |H_0| = e` come from
`FontaineWintenberger.subextension_different_order_mul_inertia_eq_lower_sum` and
`FontaineWintenberger.card_inertia_div_card_subgroup_inertia`, applied to the integer rings
`𝒪[K] → S.Integers → T.Integers`. The fixed-space count
`Langlands.InducedFixedVectors.finrank_fixedVectors_coind` rewrites each Artin summand of the
coinduced representation, which gives the Artin formula. The Swan formula follows by
subtracting the inertia codimensions.
-/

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

private theorem lower_comap_restrictScalars (i : ℕ) : (Gᵢ i).comap φ = Jᵢ i := by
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

private theorem finite_local_different_and_inertia (N : ℕ) (hN : Gᵢ N = ⊥) :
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

section ConductorSums

variable [FiniteDimensional K L]
  (F : Type*) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
  {A : Type*} [Field A] {V : Type*} [AddCommGroup V] [Module A V]
  [FiniteDimensional A V] (ρ : Representation A (L ≃ₐ[F] L) V)

private theorem local_artin_eq_sum (N : ℕ)
    (hN : ∀ i ≥ N, lowerRamificationGroup T F i = ⊥) :
    artinConductor T F ρ = ∑ i ∈ Finset.range N,
      (Nat.card (lowerRamificationGroup T F i) : ℚ) /
        Nat.card (lowerRamificationGroup T F 0) *
        ((finrank A V : ℚ) - finrank A (fixedVectors ρ (lowerRamificationGroup T F i))) := by
  let := integerAction T F
  calc
    artinConductor T F ρ =
        ∑ i ∈ Finset.range N, conductorTerm T.Integers (L ≃ₐ[F] L) ρ i := by
      unfold artinConductor Ramification.artinConductor
      let c := conductorTerm T.Integers (L ≃ₐ[F] L) ρ
      have hsupport : Function.support c ⊆ (Finset.range N : Set ℕ) := by
        intro i hi
        apply Finset.mem_range.mpr
        by_contra! h
        exact hi (conductorTerm_eq_zero T.Integers (L ≃ₐ[F] L) (hN i h))
      have hc : (Function.support c).Finite := (Finset.range N).finite_toSet.subset hsupport
      change ∑ i ∈ hc.toFinset, c i = ∑ i ∈ Finset.range N, c i
      apply Finset.sum_subset
      · intro i hi
        exact hsupport (hc.mem_toFinset.mp hi)
      · intro i _ hi
        by_contra hnz
        exact hi (hc.mem_toFinset.mpr hnz)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold conductorTerm fixedCodimension
      rw [Nat.cast_sub (Submodule.finrank_le _)]
      rfl

private theorem local_artin_eq_tame_add_swan :
    artinConductor T F ρ =
      ((finrank A V : ℚ) - finrank A (fixedVectors ρ (lowerRamificationGroup T F 0))) +
        swanConductor T F ρ := by
  unfold artinConductor swanConductor
  rw [Ramification.artinConductor_eq_tame_add_swan]
  unfold fixedCodimension
  rw [Nat.cast_sub (Submodule.finrank_le _)]
  rfl

end ConductorSums

section Coinduction

variable [FiniteDimensional K L]

omit [ValuativeRel K] [TopologicalSpace K] [FiniteDimensional K L] in
private theorem card_range :
    Nat.card H = Nat.card J :=
  Nat.card_congr (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K)).toEquiv.symm

private theorem coind_index_mul_card (i : ℕ) :
    (H ⊔ Gᵢ i).index * Nat.card (Gᵢ i) = (H).index * Nat.card (Jᵢ i) := by
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite K E L
  have hindex : (Jᵢ i).index * (H ⊔ Gᵢ i).index = (Gᵢ i).index := by
    rw [← lower_comap_restrictScalars T i, Subgroup.index_comap, ← Subgroup.relIndex_sup_right]
    exact Subgroup.relIndex_mul_index le_sup_right
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero ((Jᵢ i).index_ne_zero_of_finite))
  calc
    (Jᵢ i).index * ((H ⊔ Gᵢ i).index * Nat.card (Gᵢ i)) = Nat.card G := by
      rw [← mul_assoc, hindex, Subgroup.index_mul_card]
    _ = (H).index * Nat.card H := (Subgroup.index_mul_card H).symm
    _ = (Jᵢ i).index * ((H).index * Nat.card (Jᵢ i)) := by
      rw [card_range (K := K) (E := E) (L := L), ← Subgroup.index_mul_card (Jᵢ i)]
      ac_rfl

omit [ValuativeRel K] [TopologicalSpace K] in
private theorem coind_finrank {A : Type*} [Field A] {V : Type*} [AddCommGroup V]
    [Module A V] [FiniteDimensional A V] (ρ : Representation A J V) :
    finrank A (Representation.coindV φ ρ) = (H).index * finrank A V := by
  have h := InducedFixedVectors.finrank_fixedVectors_coind φ ρ (⊥ : Subgroup G)
  have hker : (φ).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff φ).mpr (AlgEquiv.restrictScalarsHom_injective K)
  rw [InducedFixedVectors.fixedVectors_bot, finrank_top, sup_bot_eq, MonoidHom.comap_bot,
    hker, InducedFixedVectors.fixedVectors_bot, finrank_top] at h
  exact h

private theorem coind_fixed_finrank {A : Type*} [Field A] {V : Type*} [AddCommGroup V]
    [Module A V] [FiniteDimensional A V] (ρ : Representation A J V) (i : ℕ) :
    finrank A (fixedVectors (Representation.coind φ ρ) (Gᵢ i)) =
      (H ⊔ Gᵢ i).index * finrank A (fixedVectors ρ (Jᵢ i)) := by
  rw [InducedFixedVectors.finrank_fixedVectors_coind, lower_comap_restrictScalars T]

omit [ValuativeRel K] [TopologicalSpace K] in
private theorem range_index_eq_finrank [FiniteDimensional K E] [IsGalois K L] :
    (H).index = finrank K E := by
  let : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite K E L
  let : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos : 0 < finrank E L)
  calc
    (H).index * finrank E L = Nat.card G := by
      rw [← IsGalois.card_aut_eq_finrank E L, ← card_range (K := K), Subgroup.index_mul_card]
    _ = finrank K E * finrank E L := by
      rw [IsGalois.card_aut_eq_finrank K L, Module.finrank_mul_finrank]

end Coinduction

private theorem finite_local_conductor_induction
    [IsNonarchimedeanLocalField K] [FiniteDimensional K E] [FiniteDimensional K L] [IsGalois K L]
    (S : LocalField.TopologicalData K E) :
    letI := S.topology
    letI := S.valuativeRel
    letI := S.valuativeExtension
    letI := S.localField
    let e := localRamificationFactor K E
    let f := localResidueDegree K E
    ∃ δ : ℕ, differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ ∧
      ∀ (A : Type uA) [Field A] (V : Type uV) [AddCommGroup V] [Module A V]
        [FiniteDimensional A V] (ρ : Representation A J V),
        let ρ' := Representation.coind φ ρ
        artinConductor T K ρ' =
          (f : ℚ) * (artinConductor T E ρ + (δ : ℚ) * finrank A V) ∧
        swanConductor T K ρ' =
          (f : ℚ) * (swanConductor T E ρ + ((δ : ℚ) + 1 - e) * finrank A V) := by
  let := S.topology
  let := S.valuativeRel
  let := S.valuativeExtension
  let := S.moduleTopology
  let := S.localField
  let e := localRamificationFactor K E
  let f := localResidueDegree K E
  obtain ⟨N, hN⟩ := exists_lowerRamificationGroup_eq_bot T K
  obtain ⟨δ, hδ, hsum, hratio⟩ := finite_local_different_and_inertia T S N (hN N le_rfl)
  have hN' (i : ℕ) (hi : N ≤ i) : Jᵢ i = ⊥ := by
    rw [← lower_comap_restrictScalars T i, hN i hi, MonoidHom.comap_bot,
      (MonoidHom.ker_eq_bot_iff φ).mpr (AlgEquiv.restrictScalarsHom_injective K)]
  have hindex : (H).index = e * f :=
    range_index_eq_finrank.trans (localRamificationFactor_mul_residueDegree K E
      (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap K E))).symm
  let : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite K E L
  have hg0 : (Nat.card (Gᵢ 0) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hj0 : (Nat.card (Jᵢ 0) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hscale : ((H).index : ℚ) / Nat.card (Gᵢ 0) = (f : ℚ) / Nat.card (Jᵢ 0) := by
    rw [div_eq_div_iff hg0 hj0, hindex, Nat.cast_mul, (div_eq_iff hj0).mp hratio]
    ring
  have hweight (i : ℕ) :
      ((H ⊔ Gᵢ i).index : ℚ) * Nat.card (Gᵢ i) = ((H).index : ℚ) * Nat.card (Jᵢ i) := by
    exact_mod_cast coind_index_mul_card T i
  have hinertia_index : ((H ⊔ Gᵢ 0).index : ℚ) = f := by
    apply mul_right_cancel₀ hg0
    rw [hweight]
    exact (div_eq_div_iff hg0 hj0).mp hscale
  refine ⟨δ, hδ, ?_⟩
  intro A _ V _ _ _ ρ
  let ρ' := Representation.coind φ ρ
  have hrank := coind_finrank (K := K) ρ
  have hfixed := coind_fixed_finrank T ρ
  have hterm (i : ℕ) :
      (Nat.card (Gᵢ i) : ℚ) / Nat.card (Gᵢ 0) *
          ((finrank A (Representation.coindV φ ρ) : ℚ) - finrank A (fixedVectors ρ' (Gᵢ i))) =
        (f : ℚ) * ((Nat.card (Jᵢ i) : ℚ) / Nat.card (Jᵢ 0) *
          ((finrank A V : ℚ) - finrank A (fixedVectors ρ (Jᵢ i)))) +
        ((f : ℚ) / Nat.card (Jᵢ 0) * finrank A V) *
          ((Nat.card (Gᵢ i) : ℚ) - Nat.card (Jᵢ i)) := by
    have hcalc :
        (Nat.card (Gᵢ i) : ℚ) *
          ((finrank A (Representation.coindV φ ρ) : ℚ) - finrank A (fixedVectors ρ' (Gᵢ i))) =
        ((H).index : ℚ) * ((Nat.card (Gᵢ i) : ℚ) * finrank A V -
          Nat.card (Jᵢ i) * finrank A (fixedVectors ρ (Jᵢ i))) := by
      rw [hrank, hfixed i, Nat.cast_mul, Nat.cast_mul]
      linear_combination -(finrank A (fixedVectors ρ (Jᵢ i)) : ℚ) * hweight i
    rw [div_mul_eq_mul_div, hcalc, mul_div_right_comm, hscale]
    ring
  have hArtin : artinConductor T K ρ' =
      (f : ℚ) * (artinConductor T E ρ + (δ : ℚ) * finrank A V) := by
    rw [local_artin_eq_sum T K ρ' N hN, local_artin_eq_sum T E ρ N hN']
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum]
    field_simp [hj0]
  have htameG := local_artin_eq_tame_add_swan T K ρ'
  have htameJ := local_artin_eq_tame_add_swan T E ρ
  rw [hrank, hfixed 0, hindex, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hinertia_index] at htameG
  refine ⟨hArtin, ?_⟩
  change swanConductor T K ρ' =
    (f : ℚ) * (swanConductor T E ρ + ((δ : ℚ) + 1 - e) * finrank A V)
  linear_combination hArtin - htameG + (f : ℚ) * htameJ

/-- The Artin and Swan induction formulas with the same local different exponent. -/
theorem positiveCharFiniteConductorInduction :
    PositiveCharFiniteConductorInductionStatement.{uK, uE, uL, uA, uV} := by
  intro p hp K _ _ _ _ _ E _ _ _ L _ _ _ _ _ _ S T
  obtain ⟨δ, hδ, hformulas⟩ := finite_local_conductor_induction T S
  refine ⟨δ, hδ, ?_⟩
  intro A _ V _ _ _ _ ρ
  exact hformulas A V ρ

end Langlands.Ramification.Local
