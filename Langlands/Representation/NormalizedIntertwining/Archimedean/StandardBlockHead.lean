import Langlands.Representation.Archimedean.ComplexStandardNontrivialProof
import Langlands.Representation.Archimedean.RealStandardFiniteLength
import Langlands.Representation.Archimedean.RealStandardNontrivialProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.StandardBlockSimpleQuotient

/-! # Irreducible quotients and Langlands order for standard modules -/

open scoped Matrix TensorProduct

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Automorphic.PlaceComponent (restrictCompact restrictLie)

attribute [local instance 100] LieRing.ofAssociativeRing

section StableQuotient

variable {K L M : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K M} {π : L →ₗ⁅ℂ⁆ Module.End ℂ M}

private theorem exists_covBy_top [nontriv : Nontrivial M]
    (h : WellFoundedGT (GKStableSubspaces ρ π)) :
    ∃ U : GKStableSubspaces ρ π, U ⋖ ⊤ := by
  have hbot : (⊥ : GKStableSubspaces ρ π) < ⊤ := by
    change (⊥ : Submodule ℂ M) < ⊤
    exact bot_lt_top
  obtain ⟨U, hU, hmax⟩ := h.has_min {U | U < ⊤} ⟨⊥, hbot⟩
  exact ⟨U, hU, fun _ hUS hS => hmax _ hS hUS⟩

private theorem exists_stableQuotientProjection_top (U : GKStableSubspaces ρ π) :
    let W : GKStableSubspaces ρ π := ⊤
    let R := U.val.comap W.val.subtype
    let hR := isGKSubmodule_comap_restrict U.prop W.prop
    let ρ' := (restrictCompact W.prop).quotient R hR.1
    let π' := quotientLieAction (restrictLie W.prop) R hR.2
    ∃ q : M →ₗ[ℂ] (W.val ⧸ R), Function.Surjective q ∧
      (∀ k x, q (ρ k x) = ρ' k (q x)) ∧ ∀ X x, q (π X x) = π' X (q x) := by
  intro W R hR ρ' π'
  let e : M →ₗ[ℂ] W.val := LinearMap.id.codRestrict W.val (fun _ => Submodule.mem_top)
  have he : Function.Surjective e := fun x => ⟨x.val, rfl⟩
  exact ⟨R.mkQ.comp e, R.mkQ_surjective.comp he, fun _ _ => rfl, fun _ _ => rfl⟩

end StableQuotient

/-- The ordering predicate on real parameter blocks used to sort standard modules. -/
noncomputable def realLanglandsLE (x y : RealBlock) : Bool :=
  decide (realBlockExponent y ≤ realBlockExponent x)

/-- Sorting by decreasing real exponents puts real blocks in Langlands order. -/
theorem isRealLanglandsOrdered_mergeSort (ds : List RealBlock) :
    IsRealLanglandsOrdered (ds.mergeSort realLanglandsLE) := by
  have h := List.pairwise_mergeSort (le := realLanglandsLE)
    (fun a b c hab hbc => by
      simp only [realLanglandsLE, decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (fun a b => by
      simp only [realLanglandsLE, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _)
    ds
  exact h.imp fun hab => by simpa [realLanglandsLE] using hab

/-- A compact and complexified Lie intertwiner from a real standard module satisfies
the standard intertwining relation. -/
theorem isRealStandardIntertwiner_of_map_actions {n : ℕ} {ds : List RealBlock}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (q : (realStandardBlock n ds).KFinite →ₗ[ℂ] V)
    (hK : ∀ k f, q (realStandardRep n ds k f) = ρ k (q f))
    (hL : ∀ X f, q (realStandardLie n ds X f) = π X (q f)) :
    IsRealStandardIntertwiner n ρ π ds q := by
  have h := isRealStandardIntertwiner_id n ds
  refine ⟨fun k f => ?_, fun X f => ?_⟩
  · obtain ⟨hf, he⟩ := h.1 k f
    exact ⟨hf, (congrArg q he).trans (hK _ _)⟩
  · obtain ⟨hf, he⟩ := h.2 X f
    exact ⟨hf, (congrArg q he).trans (hL _ _)⟩

/-- A compact and complexified Lie intertwiner from a complex standard module satisfies
the standard intertwining relation. -/
theorem isComplexStandardIntertwining_of_map_actions {n : ℕ} {ds : List ComplexCharacterData}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (q : (complexStandardModuleBlock n ds).KFinite →ₗ[ℂ] V)
    (hK : ∀ k f, q (complexStandardRep n ds k f) = ρ k (q f))
    (hL : ∀ X f, q (complexStandardLie n ds X f) = π X (q f)) :
    IsComplexStandardIntertwining n ρ π ds q := by
  simpa only [LinearMap.comp_id] using
    (isComplexStandardIntertwining_id n ds).comp q hK (fun X => hL (1 ⊗ₜ X))

/-- At the prescribed rank, a real standard module has a surjective intertwiner
onto an irreducible admissible Harish-Chandra module. -/
theorem realStandardBlock_exists_irreducibleQuotient {n : ℕ} {ds : List RealBlock}
    (hr : realRank ds = n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V)
      (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V),
      IsRealGKModule n ρ π ∧ IsAdmissibleGKModule ρ ∧ IsIrreducibleGKModule ρ π ∧
        ∃ q : (realStandardBlock n ds).KFinite →ₗ[ℂ] V, Function.Surjective q ∧
          (∀ k f, q (realStandardRep n ds k f) = ρ k (q f)) ∧
          ∀ X f, q (realStandardLie n ds X f) = π X (q f) := by
  obtain ⟨U, hU⟩ := exists_covBy_top (nontriv := realStandardNontrivial n ds hr)
    (RealStandardFiniteLength.realStandardFiniteLength n ds hr).2
  obtain ⟨hGK, hadm⟩ := isRealAdmissibleGKModule_stableQuotient U ⊤
    (isRealGKModule_realStandardModule n ds) (realStandardAdmissible n ds)
  have hirr := isIrreducibleGKModule_stableQuotient_of_covBy hU
  obtain ⟨q, hq, hqK, hqL⟩ := exists_stableQuotientProjection_top U
  exact ⟨_, _, _, _, _, hGK, hadm, hirr, q, hq, hqK, hqL⟩

/-- A complex standard module of finite length and the prescribed rank has a
surjective intertwiner onto an irreducible admissible Harish-Chandra module. -/
theorem complexStandardModuleBlock_exists_irreducibleQuotient {n : ℕ} {ds : List ComplexCharacterData}
    (hr : ds.length = n)
    (hacc : WellFoundedGT (GKStableSubspaces (complexStandardRep n ds) (complexStandardLie n ds))) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
      (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V),
      IsComplexGKModule n ρ π ∧ IsAdmissibleGKModule ρ ∧ IsIrreducibleGKModule ρ π ∧
        ∃ q : (complexStandardModuleBlock n ds).KFinite →ₗ[ℂ] V, Function.Surjective q ∧
          (∀ k f, q (complexStandardRep n ds k f) = ρ k (q f)) ∧
          ∀ X f, q (complexStandardLie n ds X f) = π X (q f) := by
  obtain ⟨U, hU⟩ := exists_covBy_top (nontriv := complexStandardNontrivial n ds hr) hacc
  obtain ⟨hGK, hadm⟩ := isComplexAdmissibleGKModule_stableQuotient U ⊤
    (isComplexGKModule_complexStandardModule n ds)
    (PrincipalSeries.isAdmissibleGKModule_principalSeriesRep ℂ n (complexPositionCharacter ds))
  have hirr := isIrreducibleGKModule_stableQuotient_of_covBy hU
  obtain ⟨q, hq, hqK, hqL⟩ := exists_stableQuotientProjection_top U
  exact ⟨_, _, _, _, _, hGK, hadm, hirr, q, hq, hqK, hqL⟩

end Langlands.NormalizedIntertwining.Archimedean
