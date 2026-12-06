import Langlands.Representation.Archimedean.ContinuousCoinducedExponentialTrace
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-!
# Comparing coinduced traces with Hilbert-space traces

A continuous equivariant injection from the compact section space with dense
image identifies the entire compact-picture trace with a Hilbert trace whenever
the Hilbert representation has a bounded integrated operator.
-/

set_option autoImplicit false

namespace Langlands.Archimedean

open ContRepresentation MeasureTheory
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.IsotypicTrace

variable {G V H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K P : Subgroup G} [CompactSpace K] {d : ℕ}
  {π : ContRepresentation ℂ P V} {σ : ContRepresentation ℂ (P ⊓ K : Subgroup G) V}

local notation "SectionSpace" => σ.coindV (subgroupInclusionHom inf_le_right)
local notation "compactK" => isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)

omit [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℂ V] [CompactSpace K] in
private theorem isClosed_compactSections : IsClosed (SectionSpace : Set C(K, V)) := by
  have heq : (SectionSpace : Set C(K, V)) =
      ⋂ (m : (P ⊓ K : Subgroup G)) (k : K),
        {w : C(K, V) | w (subgroupInclusionHom inf_le_right m * k) = σ m (w k)} := by
    ext w
    simp
  rw [heq]
  refine isClosed_iInter fun m => isClosed_iInter fun k => isClosed_eq ?_ ?_
  · exact (ContinuousMap.evalCLM ℂ (M := V) _).continuous
  · exact (σ m).continuous.comp (ContinuousMap.evalCLM ℂ (M := V) k).continuous

variable [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  (hσ : ∀ m : (P ⊓ K : Subgroup G), σ m = π (Subgroup.inclusion inf_le_left m))
  (hPK : Function.Surjective fun a : P × K => (a.1 : G) * (a.2 : G))
  (logP : P →ₜ* Multiplicative (Fin d → ℝ))
  (hlog : ∀ m : (P ⊓ K : Subgroup G), logP (Subgroup.inclusion inf_le_left m) = 1)
  (hP : IsClosed (P : Set G)) (hπ : Continuous fun x : P × V => π x.1 x.2)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (f : C(G, ℂ)) (hf : HasCompactSupport f) [FiniteDimensional ℂ (compactLeftTranslateSpan K f)]

private local instance : CompleteSpace V := FiniteDimensional.complete ℂ V
local notation "A" => coinducedExponentialTwistCompact hσ hPK logP hlog hP compactK hπ
local notation "T" => coinducedExponentialTwistOperator hσ hPK logP hlog hP hπ μ f hf
local notation "TraceSpace" => coinducedExponentialTwistTraceSpace f σ
local notation "Tfin" => coinducedExponentialTwistTraceOperator f hσ hPK logP hlog hP hπ μ hf

/-- The image in the Hilbert space of the compact-picture trace space. -/
noncomputable def coinducedExponentialTwistHilbertTraceRange (J : SectionSpace →L[ℂ] H) :
    Submodule ℂ H :=
  (J.toLinearMap.comp (Submodule.inclusion (show TraceSpace ≤ SectionSpace from inf_le_right))).range

/-- In a dense, continuous, injective Hilbert realization of a compact-picture
action, the bounded integrated operator is trace class and has the
finite-dimensional compact-picture trace. -/
theorem isTraceClass_and_operatorTrace_eq_coinducedExponentialTwistTrace (z : Fin d → ℂ)
    (β : G →* (H →L[ℂ] H)) (J : SectionSpace →L[ℂ] H)
    (hJ : Function.Injective J) (hdense : DenseRange J)
    (hJact : ∀ g w, J (A z g w) = β g (J w))
    (B : H →L[ℂ] H) (hB : ∀ x, B x = ∫ g, f g • β g x ∂μ) :
    IsTraceClass B ∧ operatorTrace B = coinducedExponentialTwistTrace f hσ hPK logP hlog hP hπ μ hf z := by
  let : CompleteSpace SectionSpace := (isClosed_compactSections (σ := σ)).completeSpace_coe
  have hcomm (w : SectionSpace) : B (J w) = J (T z w) := by
    let ψ : G → SectionSpace := fun g => f g • A z g w
    have horbit :=
      continuous_coinducedExponentialTwistCompact_orbit hσ hPK logP hlog hP compactK hπ z w
    have hi : Integrable ψ μ :=
      (f.continuous.smul horbit).integrable_of_hasCompactSupport hf.smul_right
    have hT : T z w = ∫ g, ψ g ∂μ := by
      apply Subtype.ext
      change (T z w).val = (SectionSpace).subtypeL (∫ g, ψ g ∂μ)
      rw [← (SectionSpace).subtypeL.integral_comp_comm hi]
      rfl
    rw [hB, hT, ← J.integral_comp_comm hi]
    simp only [ψ, map_smul, hJact]
  let J₀ : TraceSpace →ₗ[ℂ] H := J.toLinearMap.comp (Submodule.inclusion inf_le_right)
  let W := coinducedExponentialTwistHilbertTraceRange f J
  let : FiniteDimensional ℂ W := LinearMap.finiteDimensional_range J₀
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hrange (x : H) : B x ∈ W := by
    refine hdense.induction_on x (W.closed_of_finiteDimensional.preimage B.continuous) ?_
    intro w
    rw [hcomm]
    exact ⟨⟨(T z w).val, coinducedExponentialTwistOperator_mem_range
      f hσ hPK logP hlog hP hπ μ hf z w, (T z w).property⟩, rfl⟩
  let B₀ := B.codRestrict W hrange
  have hfactor : W.subtypeL.comp B₀ = B := rfl
  obtain ⟨hclass, htrace⟩ := operatorTrace_finite_compression W.subtypeL B₀
  rw [hfactor] at hclass htrace
  refine ⟨hclass, htrace.trans ?_⟩
  rw [operatorTrace_eq_linearMap_trace]
  let e : TraceSpace ≃ₗ[ℂ] W :=
    LinearEquiv.ofInjective J₀ (hJ.comp (Submodule.inclusion_injective _))
  have hconj : (B₀.comp W.subtypeL).toLinearMap = e.conj (Tfin z) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    exact hcomm (Submodule.inclusion inf_le_right x)
  rw [hconj, LinearMap.trace_conj']
  rfl

end Langlands.Archimedean
