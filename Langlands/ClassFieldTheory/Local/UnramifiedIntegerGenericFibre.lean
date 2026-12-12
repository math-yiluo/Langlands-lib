import Langlands.AlgebraicGeometry.Picard.DiscreteValuationRingSelfProductLineBundleExtensionProof
import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Mathlib.RingTheory.Localization.BaseChange

/-! # Generic fibre of the integers in an unramified extension -/

set_option autoImplicit false

noncomputable section

open ValuativeRel
open scoped TensorProduct

namespace Langlands.ClassFieldTheory.Local

universe u v

variable (K : Type u) (L : Type v)
  [Field K] [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [Field L] [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
  [Algebra K L]

variable [ValuativeExtension K L]

/-- Preservation of normalized valuations gives ramification factor one. -/
theorem localRamificationFactor_eq_one_of_discreteLocalValuation
    (h : ∀ x : K, discreteLocalValuation L (algebraMap K L x) = discreteLocalValuation K x) :
    localRamificationFactor K L = 1 := by
  have hπ := h (localUniformizer K : K)
  change discreteLocalValuation L
      ((Units.map (algebraMap K L) (localUniformizer K) : Lˣ) : L) =
    discreteLocalValuation K (localUniformizer K : K) at hπ
  rw [discreteLocalValuation_of_unit, discreteLocalValuation_of_unit,
    normalizedUnitOrder_map_uniformizer, normalizedUnitOrder_localUniformizer] at hπ
  have horder := WithZero.exp_injective hπ
  omega

private theorem baseUniformizer_irreducible : Irreducible (localIntegerUniformizer K) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (span_localIntegerUniformizer K).symm

private theorem extensionUniformizer_irreducible (h : localRamificationFactor K L = 1) :
    Irreducible (algebraMap 𝒪[K] 𝒪[L] (localIntegerUniformizer K)) := by
  have hmap := map_maximalIdeal_eq_localRamificationFactor K L
  rw [h, pow_one, ← span_localIntegerUniformizer K, Ideal.map_span, Set.image_singleton]
    at hmap
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmap.symm

private theorem unramifiedInteger_isPushout (h : localRamificationFactor K L = 1) :
    Algebra.IsPushout 𝒪[K] K 𝒪[L] L := by
  let _ : IsFractionRing 𝒪[K] K := (Valuation.integer.integers (valuation K)).isFractionRing
  let _ : IsFractionRing 𝒪[L] L := (Valuation.integer.integers (valuation L)).isFractionRing
  let _ : IsLocalization.Away (localIntegerUniformizer K) K :=
    Langlands.AlgebraicGeometry.isLocalizationAway_fractionRing_of_dvr _ _
      (baseUniformizer_irreducible K)
  have hloc : IsLocalization.Away (algebraMap 𝒪[K] 𝒪[L] (localIntegerUniformizer K)) L :=
    Langlands.AlgebraicGeometry.isLocalizationAway_fractionRing_of_dvr _ _
      (extensionUniformizer_irreducible K L h)
  have : IsLocalization
      (Algebra.algebraMapSubmonoid 𝒪[L] (Submonoid.powers (localIntegerUniformizer K))) L := by
    rwa [Algebra.algebraMapSubmonoid_powers]
  exact (Algebra.isPushout_of_isLocalization (R := 𝒪[K]) (A := K)
    (Submonoid.powers (localIntegerUniformizer K)) 𝒪[L] L).symm

/-- Base change of the upper integers to the lower field recovers the upper field. -/
def unramifiedIntegerGenericEquiv (h : localRamificationFactor K L = 1) :
    K ⊗[𝒪[K]] 𝒪[L] ≃ₐ[K] L :=
  let _ := unramifiedInteger_isPushout K L h
  Algebra.IsPushout.equiv 𝒪[K] K 𝒪[L] L

@[simp]
theorem unramifiedIntegerGenericEquiv_tmul (h : localRamificationFactor K L = 1)
    (x : K) (y : 𝒪[L]) :
    unramifiedIntegerGenericEquiv K L h (x ⊗ₜ[𝒪[K]] y) = algebraMap K L x * (y : L) :=
  let _ := unramifiedInteger_isPushout K L h
  Algebra.IsPushout.equiv_tmul 𝒪[K] K 𝒪[L] L x y

end Langlands.ClassFieldTheory.Local
