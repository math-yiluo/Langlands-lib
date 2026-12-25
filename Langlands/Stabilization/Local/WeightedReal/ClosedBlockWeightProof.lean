import Langlands.Stabilization.Local.WeightedReal.ClosedBlockWeight
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # The graph defined by weighted components -/

noncomputable section

open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace
open Langlands.TraceFormula.IsotypicTrace (operatorTrace_eq_linearMap_trace)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

namespace ClosedBlockWeight

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {K : Type v} [Group K] {F : Submodule ℂ V} {ρ : Representation ℂ K F}
  {I : Type w} {p : I → F →ₗ[ℂ] F} (hp : IsBlockFamily ρ p)
  {ℓ : ∀ i, V →L[ℂ] (p i).range} (hℓ : ∀ i (x : F), (ℓ i x).val = p i x)
  (M : ∀ i, (p i).range →L[ℂ] (p i).range)

/-- The component functionals separate vectors by testing the trace on a rank one map. -/
private theorem separates [∀ i, FiniteDimensional ℂ (p i).range]
    (ht : ∀ U : V →L[ℂ] V, IsTraceClass U →
      HasSum (fun i => LinearMap.trace ℂ (p i).range (actionOnType _ (ℓ i) U).toLinearMap)
        (operatorTrace U)) (x : V) (hx : ∀ i, ℓ i x = 0) : x = 0 := by
  let e := (ContinuousLinearMap.id ℂ ℂ).smulRight x
  let q := innerSL ℂ x
  obtain ⟨hc, ht'⟩ := operatorTrace_finite_compression e q
  have hzero (i : I) : actionOnType _ (ℓ i) (e.comp q) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    change ℓ i (q y.val.val • x) = 0
    rw [map_smul, hx, smul_zero]
  have hsum := ht _ hc
  have htrace : operatorTrace (e.comp q) = 0 := by
    simp only [hzero, ContinuousLinearMap.toLinearMap_zero, map_zero] at hsum
    exact hsum.unique hasSum_zero
  have he : (q.comp e).toLinearMap = ⟪x, x⟫_ℂ • LinearMap.id := by
    apply LinearMap.ext
    intro z
    change ⟪x, z • x⟫_ℂ = ⟪x, x⟫_ℂ * z
    rw [inner_smul_right, mul_comm]
  rw [ht', operatorTrace_eq_linearMap_trace, he, map_smul, LinearMap.trace_id] at htrace
  simpa using htrace

omit [CompleteSpace V] in
include hp hℓ in
private theorem proj_self (i : I) (y : (p i).range) : ℓ i y.val.val = y := by
  apply Subtype.ext
  rw [hℓ]
  obtain ⟨_, z, rfl⟩ := y
  exact hp.idem i z

omit [CompleteSpace V] in
include hp hℓ in
private theorem proj_other {i j : I} (h : i ≠ j) (y : (p j).range) : ℓ i y.val.val = 0 := by
  apply Subtype.ext
  rw [hℓ]
  obtain ⟨_, z, rfl⟩ := y
  exact hp.orth i j h z

omit [CompleteSpace V] in
include hp hℓ in
private theorem finite_image (x : F) : ∃ y : F, ∀ i, ℓ i y = M i (ℓ i x) := by
  classical
  obtain ⟨s, hs⟩ := hp.sum x
  refine ⟨∑ i ∈ s, (M i (ℓ i x)).val, fun i => ?_⟩
  change ℓ i (F.subtype _) = _
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · exact proj_self hp hℓ i _
  · intro j _ hj
    exact proj_other hp hℓ hj.symm _
  · intro hi
    have hx : ℓ i x = 0 := by
      apply Subtype.ext
      rw [hℓ]
      change p i x = 0
      rw [hs]
      rw [map_sum]
      exact Finset.sum_eq_zero (fun j hj => hp.orth i j (by rintro rfl; contradiction) x)
    change ℓ i (M i (ℓ i x)).val.val = _
    rw [hx, map_zero, proj_self hp hℓ]

include hp hℓ in
private theorem summable_image (x : V) (hx : Summable (fun i => ‖M i‖ * ‖ℓ i x‖)) :
    ∃ y : V, (∀ i, ℓ i y = M i (ℓ i x)) ∧ HasSum (fun i => (M i (ℓ i x)).val.val) y ∧
      ‖y‖ ≤ ∑' i, ‖M i‖ * ‖ℓ i x‖ := by
  let f := fun i => (M i (ℓ i x)).val.val
  have hb (i : I) : ‖f i‖ ≤ ‖M i‖ * ‖ℓ i x‖ := (M i).le_opNorm _
  have hf : Summable f := Summable.of_norm_bounded hx hb
  refine ⟨∑' i, f i, fun i => ?_, hf.hasSum, tsum_of_norm_bounded hx.hasSum hb⟩
  rw [(ℓ i).map_tsum hf, tsum_eq_single i (fun j hj => proj_other hp hℓ hj.symm _)]
  exact proj_self hp hℓ i _

end ClosedBlockWeight

open ClosedBlockWeight

/-- The maximal domain on which the weighted components are the components
of a Hilbert space vector carries a closed operator. -/
theorem closedBlockWeight : ClosedBlockWeightStatement.{u,v,w} := by
  intro V _ _ _ K _ F ρ I p hp
  let := hp.fin
  intro ℓ hℓ ht M
  have unique (x y : V) (h : ∀ i, ℓ i x = ℓ i y) : x = y := by
    apply sub_eq_zero.mp
    exact separates ht (x - y) fun i => by rw [map_sub, h, sub_self]
  let D : Submodule ℂ V :=
    { carrier := {x | ∃ y, ∀ i, ℓ i y = M i (ℓ i x)}
      zero_mem' := ⟨0, fun i => by simp⟩
      add_mem' := by
        rintro x z ⟨y, hy⟩ ⟨w, hw⟩
        exact ⟨y + w, fun i => by rw [map_add, hy, hw, map_add, map_add]⟩
      smul_mem' := by
        rintro c x ⟨y, hy⟩
        exact ⟨c • y, fun i => by rw [map_smul, hy, map_smul, map_smul]⟩ }
  have hd (x : D) : ∃ y, ∀ i, ℓ i y = M i (ℓ i x) := x.property
  let W : D →ₗ[ℂ] V :=
    { toFun := fun x => (hd x).choose
      map_add' := by
        intro x z
        apply unique
        intro i
        rw [(hd _).choose_spec, map_add, (hd _).choose_spec, (hd _).choose_spec]
        rw [Submodule.coe_add, map_add, map_add]
      map_smul' := by
        intro c x
        apply unique
        intro i
        rw [(hd _).choose_spec, map_smul, (hd _).choose_spec]
        rw [Submodule.coe_smul_of_tower, map_smul, map_smul, RingHom.id_apply] }
  have hw (x : D) (i : I) : ℓ i (W x) = M i (ℓ i x) := (hd x).choose_spec i
  have graph (x y : V) : (∃ hx : x ∈ D, W ⟨x, hx⟩ = y) ↔ ∀ i, ℓ i y = M i (ℓ i x) := by
    constructor
    · rintro ⟨hx, rfl⟩
      exact hw ⟨x, hx⟩
    · intro hy
      have hx : x ∈ D := ⟨y, hy⟩
      exact ⟨hx, unique _ _ fun i => (hw ⟨x, hx⟩ i).trans (hy i).symm⟩
  have hF : F ≤ D := by
    intro x hx
    obtain ⟨y, hy⟩ := finite_image hp hℓ M ⟨x, hx⟩
    exact ⟨y, hy⟩
  refine ⟨D, W, hF, ?_, graph, ?_, ?_, ?_⟩
  · have hset : Set.range (fun x : D => (x.val, W x)) =
        ⋂ i, {z : V × V | ℓ i z.2 = M i (ℓ i z.1)} := by
      ext ⟨x, y⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, ← graph, Set.mem_range]
      constructor
      · rintro ⟨z, he⟩
        cases he
        exact ⟨z.property, rfl⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    unfold IsClosedWeight
    rw [hset]
    exact isClosed_iInter fun i => isClosed_eq ((ℓ i).continuous.comp continuous_snd)
      ((M i).continuous.comp ((ℓ i).continuous.comp continuous_fst))
  · intro x
    obtain ⟨y, hy⟩ := finite_image hp hℓ M x
    obtain ⟨_, he⟩ := (graph x y).mpr hy
    rw [he]
    exact y.property
  · intro x hx
    obtain ⟨y, hy, hs, hb⟩ := summable_image hp hℓ M x hx
    obtain ⟨hdx, he⟩ := (graph x y).mpr hy
    exact ⟨hdx, he.symm ▸ hs, he.symm ▸ hb⟩
  · intro U A hA hU
    apply (ht A hA).congr_fun
    intro i
    have he : actionOnType _ (ℓ i) A = (M i).comp (actionOnType _ (ℓ i) U) := by
      apply ContinuousLinearMap.ext
      intro y
      obtain ⟨hx, he⟩ := hU y.val.val
      exact (graph _ _).mp ⟨hx, he.symm⟩ i
    rw [he]
    rfl

end Langlands.Stabilization.Local.WeightedReal
