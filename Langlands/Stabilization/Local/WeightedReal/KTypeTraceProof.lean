import Langlands.Stabilization.Local.WeightedReal.KTypeTrace
import Langlands.Analysis.TraceClassIdealProof

/-! # Proof of the expansion over compact types -/

noncomputable section

open MeasureTheory Langlands Langlands.Archimedean Langlands.RealReductive
open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

section Abstract

variable {K : Type*} [Group K] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {F : Submodule ℂ V} {ρ : Representation ℂ K F}

private theorem comm_proj [IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule]
    (i : KFiniteDual.Block ρ) (W : ρ.IntertwiningMap ρ) (x : F) :
    KFiniteDual.proj i (W x) = W (KFiniteDual.proj i x) :=
  KFiniteDual.blockProj_comm i
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ W) x

private theorem continuous_coeff [TopologicalSpace K]
    (hfin : ∀ x : F, FiniteVectors.IsFiniteVector ρ x)
    (hc : ∀ x : F, Continuous fun k => ρ k x) (x : F) (φ : F →ₗ[ℂ] ℂ) :
    Continuous fun k => φ (ρ k x) := by
  let S := FiniteVectors.orbitSpan ρ x
  have : FiniteDimensional ℂ S := hfin x
  have ho : Continuous fun k => (⟨ρ k x, FiniteVectors.action_mem_orbitSpan ρ k x⟩ : S) :=
    (hc x).subtype_mk _
  exact (φ.comp S.subtype).continuous_of_finiteDimensional.comp ho

private theorem action_weight_eq (p : F →ₗ[ℂ] F) [FiniteDimensional ℂ p.range]
    (hid : ∀ x, p (p x) = p x) (ℓ : V →L[ℂ] p.range)
    (hℓ : ∀ x : F, (ℓ x).val = p x)
    (W : F →ₗ[ℂ] F) (hw : ∀ x, p (W x) = W (p x)) (U L : V →L[ℂ] V)
    (he : ∀ x, ∃ hx : U x ∈ F, L x = (W ⟨U x, hx⟩ : V)) :
    actionOnType _ ℓ L = (weightOnType p W).comp (actionOnType _ ℓ U) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (ℓ (L x.val.val)).val = p (W (ℓ (U x.val.val)).val)
  obtain ⟨hx, h⟩ := he x.val.val
  rw [h, hℓ]
  let y : F := ⟨U x.val.val, hx⟩
  change p (W y) = p (W (ℓ y).val)
  rw [hℓ, hw, hw, hid]

variable [CompleteSpace V] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- The expansion for a dense invariant subspace of finite vectors of a jointly continuous
Hilbert representation of a compact group, when the representation on that subspace is
admissible. -/
private theorem expansion (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (σ : K →* (V →L[ℂ] V)) (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (hF : Dense (F : Set V)) (hρ : ∀ k x, (ρ k x : V) = σ k x)
    (hfin : ∀ x : F, FiniteVectors.IsFiniteVector ρ x)
    (hadm : IsAdmissibleGKModule ρ) : HasKTypeTraceExpansion F ρ := by
  have hc (x : F) : Continuous fun k => ρ k x := by
    refine continuous_induced_rng.mpr ?_
    change Continuous fun k => (ρ k x : V)
    simp_rw [hρ]
    exact hσ.comp (continuous_id.prodMk continuous_const)
  have hcont := continuous_coeff hfin hc
  let := KFiniteDual.isSemisimpleModule hfin hcont
  let p := fun i : KFiniteDual.Block ρ => KFiniteDual.proj i
  have hp : IsBlockFamily ρ p := isBlockFamily_proj hfin hcont hadm
  let := hp.fin
  obtain ⟨ℓ, hℓ, -⟩ := exists_hasSum_blockTrace μ σ hσ F hF ρ hρ p hp 0 isTraceClass_zero
  have ordinary (U : V →L[ℂ] V) (hU : IsTraceClass U) :
      HasSum (fun i => LinearMap.trace ℂ (p i).range
        (actionOnType _ (ℓ i) U).toLinearMap) (operatorTrace U) := by
    obtain ⟨m, hm, hsum⟩ := exists_hasSum_blockTrace μ σ hσ F hF ρ hρ p hp U hU
    have he : m = ℓ := by
      funext i
      apply DFunLike.coe_injective
      refine Continuous.ext_on hF (m i).continuous (ℓ i).continuous ?_
      intro x hx
      exact Subtype.ext ((hm i ⟨x, hx⟩).trans (hℓ i ⟨x, hx⟩).symm)
    rw [he] at hsum
    exact hsum
  refine ⟨inferInstance, hp, ℓ, hℓ, ordinary, ?_⟩
  intro W U c h
  obtain ⟨L, -, hL, rfl, he⟩ := h
  refine (ordinary L hL).congr_fun fun i => ?_
  rw [action_weight_eq (p i) (hp.idem i) (ℓ i) (hℓ i) W.toLinearMap
    (comm_proj i W) U L he]
  rfl

end Abstract

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The compact type expansion of finite weighted traces for an admissible Hilbert
representation of a real reductive group and its chosen maximal compact subgroup. -/
theorem kTypeTrace
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    KTypeTraceStatement.{u,v,w} 𝔸 G := by
  intro R π hadm F
  let τ := π.toFrechet.linearRepresentation.comp R.maximalCompact.subtype
  let ρ : Representation ℂ R.maximalCompact F := FiniteVectors.representation τ
  have hρ (k : R.maximalCompact) (x : F) : (ρ k x : π.Space) = π.action (k : G) x := rfl
  have hF : Dense (F : Set π.Space) := by
    have hd := dense_harishChandraSpace R π.toFrechet
    rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm] at hd
    exact hd
  refine expansion R.maximalCompactHaar (π.action.comp R.maximalCompact.subtype)
    (continuous_action_maximalCompact (R := R) (π := π.toFrechet)) hF hρ ?_ ?_
  · intro x
    exact (FiniteVectors.isFiniteVector_map_iff (FiniteVectors.inclusion τ)
      (FiniteVectors.inclusion_injective τ) x).mp x.property
  · exact isAdmissibleGKModule_of_submodule_of_isAdmissibleLC
      (π := π.toFrechet) (K := R.maximalCompact) ρ hρ hadm

end Langlands.Stabilization.Local.WeightedReal
