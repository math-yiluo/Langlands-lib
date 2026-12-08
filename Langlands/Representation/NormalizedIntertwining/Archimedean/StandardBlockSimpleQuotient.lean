import Langlands.Automorphic.CuspidalArchimedeanGenericComponentReduction
import Langlands.Representation.Archimedean.ComplexStandardSurjectionInjectiveReduction
import Langlands.Representation.Archimedean.GKModuleQuotient
import Langlands.Representation.Archimedean.GKStableQuotient
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.Archimedean.StandardQuotientDensity
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockParameterExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.StandardInductionBlock

/-! # Standard modules surject onto simple coefficient subquotients -/

open scoped Matrix TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Automorphic.PlaceComponent (restrictCompact restrictLie
  isRealGKModule_restrict isComplexGKModule_restrict)

attribute [local instance 100] LieRing.ofAssociativeRing

section StableQuotient

variable {K L M : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ K M} {π : L →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- The projection from a stable subspace onto its restricted quotient
realizes the quotient as a subquotient of the original module. -/
theorem isGKSubquotientMap_stableQuotient (U W : GKStableSubspaces ρ π) :
    let R := U.val.comap W.val.subtype
    let hR := isGKSubmodule_comap_restrict U.prop W.prop
    IsGKSubquotientMap ((restrictCompact W.prop).quotient R hR.1)
      (quotientLieAction (restrictLie W.prop) R hR.2) W.prop R.mkQ :=
  ⟨Submodule.mkQ_surjective _, fun _ _ => rfl, fun _ _ => rfl⟩

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

private theorem isAdmissibleGKModule_stableQuotient (U W : GKStableSubspaces ρ π)
    (hadm : IsAdmissibleGKModule ρ)
    (hfin : ∀ w : W.val, FiniteVectors.IsFiniteVector (restrictCompact W.prop) w)
    (hcont : ∀ (w : W.val) (ℓ : W.val →ₗ[ℂ] ℂ),
      Continuous fun k => ℓ (restrictCompact W.prop k w)) :
    let R := U.val.comap W.val.subtype
    let hR := isGKSubmodule_comap_restrict U.prop W.prop
    IsAdmissibleGKModule ((restrictCompact W.prop).quotient R hR.1) := by
  intro R hR
  let inc : (restrictCompact W.prop).IntertwiningMap ρ :=
    W.val.subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
  exact isAdmissibleGKModule_compactQuotient _ R hR.1 hfin hcont
    (hadm.of_injective inc Subtype.val_injective)

end StableQuotient

open HarishChandraPair (coefficientIntertwiners mem_coefficientIntertwiners)
open RealWeightNormalization

section Real

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {κ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {τ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Stable subquotients of an admissible real Harish-Chandra module are admissible
Harish-Chandra modules. -/
theorem isRealAdmissibleGKModule_stableQuotient (U W : GKStableSubspaces κ τ)
    (hκ : IsRealGKModule n κ τ) (ha : IsAdmissibleGKModule κ) :
    let R := U.val.comap W.val.subtype
    let hR := isGKSubmodule_comap_restrict U.prop W.prop
    let ρ := (restrictCompact W.prop).quotient R hR.1
    let π := quotientLieAction (restrictLie W.prop) R hR.2
    IsRealGKModule n (V := W.val ⧸ R) ρ π ∧ IsAdmissibleGKModule ρ := by
  intro R hR ρ π
  have hW := isRealGKModule_restrict W.prop hκ
  exact ⟨hW.of_surjective (compactQuotientProjection _ R hR.1) R.mkQ_surjective
      (fun _ _ => rfl), isAdmissibleGKModule_stableQuotient U W ha hW.1 hW.2.1⟩

/-- A simple subquotient of an admissible real Harish-Chandra module receives a
surjective intertwiner from an ordered standard module with positive weights. -/
theorem realStandardBlock_simpleQuotient {U W : GKStableSubspaces κ τ}
    (hκ : IsRealGKModule n κ τ) (ha : IsAdmissibleGKModule κ)
    (h : U ⋖ W) :
    let R := U.val.comap W.val.subtype
    let hR := isGKSubmodule_comap_restrict U.prop W.prop
    let ρ := (restrictCompact W.prop).quotient R hR.1
    let π := quotientLieAction (restrictLie W.prop) R hR.2
    IsRealGKModule n (V := W.val ⧸ R) ρ π ∧ IsAdmissibleGKModule ρ ∧
      ∃ es : List RealBlock, realRank es = n ∧ IsRealLanglandsOrdered es ∧
        (∀ d, RealBlock.induced d ∈ es → 0 < d.weight) ∧
        ∃ B : coefficientIntertwiners (realStandardBlock n es).gkRep
            (realStandardBlock n es).gkLie ρ π,
          B.val ≠ 0 ∧ Function.Surjective B.val ∧ IsRealStandardIntertwiner n ρ π es B.val := by
  intro R hR ρ π
  obtain ⟨hGK, hadm⟩ := isRealAdmissibleGKModule_stableQuotient U W hκ ha
  have hirr : IsIrreducibleGKModule ρ π := isIrreducibleGKModule_stableQuotient_of_covBy h
  obtain ⟨es, hr, ho, B, hB0, hB⟩ := realLanglandsQuotient n _ ρ π hGK hirr hadm
  have he : realStandardModule n (normalizeBlocks es) = realStandardModule n es :=
    realStandardModule_normalizeBlocks n es
  obtain ⟨B', hB'0, hB'⟩ :
      ∃ B' : (realStandardBlock n (normalizeBlocks es)).KFinite →ₗ[ℂ] (W.val ⧸ R),
        B' ≠ 0 ∧ IsRealStandardIntertwiner n ρ π (normalizeBlocks es) B' := by
    change ∃ B' : kFiniteFunctions (realStandardModule n (normalizeBlocks es))
        (unitaryCompact ℝ n) →ₗ[ℂ] (W.val ⧸ R),
      B' ≠ 0 ∧ IsRealStandardIntertwiner n ρ π (normalizeBlocks es) B'
    unfold IsRealStandardIntertwiner at hB ⊢
    rw [he]
    exact ⟨B, hB0, hB⟩
  refine ⟨hGK, hadm, normalizeBlocks es, (realRank_normalizeBlocks es).trans hr,
    isRealLanglandsOrdered_normalizeBlocks ho, weight_pos_of_mem_normalizeBlocks es,
    ⟨B', mem_coefficientIntertwiners.mpr ⟨hB'.map_realStandardRep, hB'.map_realStandardLie⟩⟩,
    hB'0, hB'.surjective hirr hB'0, hB'⟩

end Real

section Complex

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {κ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
  {τ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Stable subquotients of an admissible complex Harish-Chandra module are admissible
Harish-Chandra modules. -/
theorem isComplexAdmissibleGKModule_stableQuotient (U W : GKStableSubspaces κ τ)
    (hκ : IsComplexGKModule n κ τ) (ha : IsAdmissibleGKModule κ) :
    let R := U.val.comap W.val.subtype
    let hR := isGKSubmodule_comap_restrict U.prop W.prop
    let ρ := (restrictCompact W.prop).quotient R hR.1
    let π := quotientLieAction (restrictLie W.prop) R hR.2
    IsComplexGKModule n (V := W.val ⧸ R) ρ π ∧ IsAdmissibleGKModule ρ := by
  intro R hR ρ π
  have hW := isComplexGKModule_restrict W.prop hκ
  exact ⟨hW.of_surjective (compactQuotientProjection _ R hR.1) R.mkQ_surjective
      (fun _ _ => rfl), isAdmissibleGKModule_stableQuotient U W ha hW.1 hW.2.1⟩

/-- A simple subquotient of an admissible complex Harish-Chandra module receives
a surjective intertwiner from an ordered standard module. -/
theorem complexStandardModuleBlock_simpleQuotient {U W : GKStableSubspaces κ τ}
    (hκ : IsComplexGKModule n κ τ) (ha : IsAdmissibleGKModule κ)
    (h : U ⋖ W) :
    let R := U.val.comap W.val.subtype
    let hR := isGKSubmodule_comap_restrict U.prop W.prop
    let ρ := (restrictCompact W.prop).quotient R hR.1
    let π := quotientLieAction (restrictLie W.prop) R hR.2
    IsComplexGKModule n (V := W.val ⧸ R) ρ π ∧ IsAdmissibleGKModule ρ ∧
      ∃ es : List ComplexCharacterData, es.length = n ∧ IsComplexLanglandsOrdered es ∧
        ∃ B : coefficientIntertwiners (complexStandardModuleBlock n es).gkRep
            (complexStandardModuleBlock n es).gkLie ρ π,
          B.val ≠ 0 ∧ Function.Surjective B.val ∧ IsComplexStandardIntertwining n ρ π es B.val := by
  intro R hR ρ π
  obtain ⟨hGK, hadm⟩ := isComplexAdmissibleGKModule_stableQuotient U W hκ ha
  have hirr : IsIrreducibleGKModule ρ π := isIrreducibleGKModule_stableQuotient_of_covBy h
  obtain ⟨es, hr, ho, B, hB0, hB⟩ := complexLanglandsQuotient n _ ρ π hGK hirr hadm
  refine ⟨hGK, hadm, es, hr, ho,
    ⟨B, mem_coefficientIntertwiners.mpr ⟨hB.map_rep, hB.map_lie⟩⟩,
    hB0, surjective_of_isComplexStandardIntertwining n hirr hB hB0, hB⟩

end Complex

end Langlands.NormalizedIntertwining.Archimedean
