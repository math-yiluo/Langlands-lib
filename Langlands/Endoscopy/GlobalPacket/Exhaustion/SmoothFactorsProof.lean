import Langlands.Endoscopy.GlobalPacket.Exhaustion.SmoothFactors
import Langlands.Representation.Unitary.Completion
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-! # Fixed vectors and traces in the Hilbert completion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace
open scoped Classical

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

private theorem chooseVector {V : Type w} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (S : Submodule ℂ V) [FiniteDimensional ℂ S] :
    ∃ x : V, x ≠ 0 ∧ (Module.finrank ℂ S = 1 → S = Submodule.span ℂ {x}) := by
  by_cases h : Module.finrank ℂ S = 1
  · have : Nontrivial S := Module.nontrivial_of_finrank_pos (by rw [h]; exact Nat.zero_lt_one)
    obtain ⟨x,hx⟩ := exists_ne (0 : S)
    have hn : x.val ≠ 0 := fun hh => hx (Subtype.ext hh)
    refine ⟨x.val, hn, fun _ => Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.property)
    · rw [h,finrank_span_singleton hn]
  · obtain ⟨x,hx⟩ := exists_ne (0 : V)
    exact ⟨x,hx,fun hh => (h hh).elim⟩

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (R : LocalAction.{w} G) (j : V →ₗ[ℂ] R.H)
    (hinj : Function.Injective j) (hd : DenseRange j) (he : ∀ g x, j (ρ g x) = R.ρ g (j x))

include hinj hd he in
private theorem trace_smooth (μ : Measure G) [μ.IsHaarMeasure] (f : SchwartzBruhat G) :
    (∀ x, R.act μ f (j x) = j (Hecke.integratedAction μ ρ hρ.1 f x)) ∧
    IsTraceClass (R.act μ f) ∧ operatorTrace (R.act μ f) = Character.distribution μ ρ hρ f := by
  let T := Hecke.integratedAction μ ρ hρ.1 f
  have ht (x : V) : R.act μ f (j x) = j (T x) := by
    have hi : Integrable (f : G → ℂ) μ :=
      f.locallyConstant.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    rw [LocalAction.act, dite_eq_left hi, map_integratedAction R.ρ ρ μ R.continuous hρ.1 j he f x]
    rfl
  let S := LinearMap.range T
  have : FiniteDimensional ℂ S := Hecke.integratedAction_finiteDimensional_range μ ρ hρ f
  have : FiniteDimensional ℂ (S.map j) := Module.Finite.map _ _
  have hmap (y) : R.act μ f y ∈ S.map j := by
    refine hd.induction_on (p := fun z => R.act μ f z ∈ S.map j) y ?_ ?_
    · exact (S.map j).closed_of_finiteDimensional.preimage (R.act μ f).continuous
    · intro x
      exact ⟨T x, ⟨x,rfl⟩, (ht x).symm⟩
  have tc : IsTraceClass (R.act μ f) :=
    (operatorTrace_finite_compression (S.map j).subtypeL ((R.act μ f).codRestrict _ hmap)).1
  refine ⟨ht,tc,?_⟩
  rw [Character.distribution_eq_subspace μ ρ hρ f S le_rfl]
  exact operatorTrace_eq_trace_of_range (R.act μ f) tc j hinj S _ hmap (fun x => ht x.val)

end

theorem smoothFactors : SmoothFactorsStatement.{w} := by
  intro G _ _ _ _ _ _ _ _ _ V _ _ _ ρ hρ hu K
  obtain ⟨b⟩ := hu
  have := hρ.2 K
  obtain ⟨x,hx,hline⟩ := chooseVector (fixedVectors ρ K.toSubgroup)
  let j := b.toHilbert
  have hn : j x ≠ 0 := fun h => hx (b.toHilbert_injective (h.trans (map_zero j).symm))
  let c := (‖j x‖ : ℂ)⁻¹
  have hc : IsUnit c := isUnit_iff_ne_zero.mpr (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hn))
  let π : G →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion) := {
    toFun := b.completedLinearMap
    map_one' := ContinuousLinearMap.ext (b.completedLinearMap_one)
    map_mul' := fun g k => ContinuousLinearMap.ext (b.completedLinearMap_mul g k) }
  let R : LocalAction.{w} G := {
    H := b.HilbertCompletion
    ρ := π
    norm := b.completedRepresentation_norm
    continuous := b.continuous_completedOrbit hρ.1
    unit := c • j x
    norm_unit := by
      rw [norm_smul, show ‖c‖ = ‖j x‖⁻¹ by simp [c], inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)] }
  have he (g v) : j (ρ g v) = R.ρ g (j v) := (b.completedRepresentation_toHilbert g v).symm
  have hfix (W : OpenSubgroup G) : R.fixed W.toSubgroup = (fixedVectors ρ W.toSubgroup).map j := by
    ext w
    constructor
    · intro hw
      exact exists_fixed_preimage_of_mem_closure R.ρ ρ Measure.haar R.norm R.continuous hρ j he
        b.toHilbert_injective W w (b.denseRange_toHilbert w) hw
    · rintro ⟨v,hv,rfl⟩ k hk
      rw [← he, show ρ k v = v from hv ⟨k,hk⟩]
  refine ⟨R,j,b.toHilbert_injective,b.denseRange_toHilbert,he,?_,?_,
    trace_smooth ρ hρ R j b.toHilbert_injective b.denseRange_toHilbert he⟩
  · intro W
    refine ⟨hfix W,?_⟩
    rw [hfix]
    have := hρ.2 W
    exact Module.Finite.map _ _
  · intro h
    rw [hfix,hline h,Submodule.map_span,Set.image_singleton]
    exact (Submodule.span_singleton_smul_eq hc (j x)).symm

end Langlands.Endoscopy.GlobalPacket.Exhaustion
