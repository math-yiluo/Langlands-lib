import Langlands.Analysis.ConvergentPowerSeries.ClosedLinearRelations
import Langlands.Analysis.SeveralComplex.HolomorphicTaylorCoefficients
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Uniform vanishing along a convergent sequence of evaluation relations. -/

open Filter Topology Set
open scoped Uniformity UniformConvergence

noncomputable section

namespace Langlands.Analysis.SeveralComplex

open ConvergentPowerSeries

private theorem uniform_eventual_kernel {E : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
    (u : ℕ → E →L[ℂ] ℂ) (h : IsClosed {f | ∀ᶠ n in atTop, u n f = 0}) :
    ∃ N : ℕ, ∀ f : E, (∀ᶠ n in atTop, u n f = 0) → ∀ n ≥ N, u n f = 0 := by
  let W : Submodule ℂ E := {
    carrier := {f | ∀ᶠ n in atTop, u n f = 0}
    zero_mem' := by simp
    add_mem' := by
      intro f g hf hg
      filter_upwards [hf, hg] with n hn hm
      rw [map_add, hn, hm, add_zero]
    smul_mem' := by
      intro c f hf
      filter_upwards [hf] with n hn
      rw [map_smul, hn, smul_zero] }
  have hW : IsClosed (W : Set E) := h
  let : CompleteSpace W := hW.completeSpace_coe
  let : FirstCountableTopology W := TopologicalSpace.Subtype.firstCountableTopology _
  let : IsUniformAddGroup W := W.toAddSubgroup.isUniformAddGroup
  have : (𝓤 W).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    infer_instance
  let V : ℕ → Submodule ℂ W := fun N => ⨅ n ≥ N, ((u n).comp W.subtypeL).ker
  have memV (N : ℕ) (f : W) : f ∈ V N ↔ ∀ n ≥ N, u n f.val = 0 := by
    simp [V, Submodule.mem_iInf]
  have hclosed (N : ℕ) : IsClosed (V N : Set W) := by
    rw [show (V N : Set W) = ⋂ n ≥ N, {f : W | u n f.val = 0} by
      ext f
      simp only [SetLike.mem_coe, memV, mem_iInter, mem_ofPred_eq]]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_eq ((u n).continuous.comp continuous_subtype_val) continuous_const
  have hcov : (⋃ N, (V N : Set W)) = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, u n f.val = 0 from f.property)
    exact mem_iUnion.2 ⟨N, (memV N f).2 hN⟩
  obtain ⟨N, hN⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcov
  refine ⟨N, fun f hf => (memV N ⟨f, hf⟩).1 ?_⟩
  rw [(V N).eq_top_of_nonempty_interior' hN]
  exact Submodule.mem_top

variable {d : ℕ} {I : Type*} [Fintype I]

local notation "R" => convergentSubalgebra (Fin d)

/-- Germ tuples satisfying a sequence of linear conditions from some index on. -/
def eventualRelations (x : ℕ → Fin d → ℂ) (hx : Tendsto x atTop (𝓝 0))
    (c : ℕ → (I → ℂ) →ₗ[ℂ] ℂ) : Submodule R (I → R) where
  carrier := {q | ∀ᶠ n in atTop, c n (fun i => eval (q i).val (x n)) = 0}
  zero_mem' := by
    exact Eventually.of_forall fun n => by
      simp [eval]
      exact map_zero (c n)
  add_mem' := by
    intro q r hq hr
    have ha : ∀ᶠ n in atTop, ∀ i, eval ((q i).val + (r i).val) (x n) =
        eval (q i).val (x n) + eval (r i).val (x n) := by
      exact eventually_all.mpr fun i => hx.eventually
        ((mem_convergentSubalgebra.mp (q i).property).eval_add_eventuallyEq
          (mem_convergentSubalgebra.mp (r i).property))
    filter_upwards [hq, hr, ha] with n hn hm he
    change c n (fun i => eval ((q i).val + (r i).val) (x n)) = 0
    rw [funext he, show (fun i => eval (q i).val (x n) + eval (r i).val (x n)) =
      (fun i => eval (q i).val (x n)) + (fun i => eval (r i).val (x n)) from rfl,
      map_add, hn, hm, add_zero]
  smul_mem' := by
    intro a q hq
    have ha : ∀ᶠ n in atTop, ∀ i, eval (a.val * (q i).val) (x n) =
        eval a.val (x n) * eval (q i).val (x n) := by
      exact eventually_all.mpr fun i => hx.eventually
        ((mem_convergentSubalgebra.mp a.property).eval_mul_eventuallyEq
          (mem_convergentSubalgebra.mp (q i).property))
    filter_upwards [hq, ha] with n hn he
    change c n (fun i => eval (a.val * (q i).val) (x n)) = 0
    rw [funext he, show (fun i => eval a.val (x n) * eval (q i).val (x n)) =
      eval a.val (x n) • (fun i => eval (q i).val (x n)) from rfl,
      map_smul, hn, smul_zero]

/-- A common tail works for all holomorphic tuples that satisfy the linear evaluation
relations eventually. No boundedness or regularity of the linear forms is needed. -/
theorem uniform_eventual_relations {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {p : U} {z : ℕ → U} (hz : Tendsto z atTop (𝓝 p)) (c : ℕ → (I → ℂ) →ₗ[ℂ] ℂ) :
    ∃ N : ℕ, ∀ f : I → holomorphicFunctions U,
      (∀ᶠ n in atTop, c n (fun i => (f i).val (z n)) = 0) →
      ∀ n ≥ N, c n (fun i => (f i).val (z n)) = 0 := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : FirstCountableTopology C(U, ℂ) := inferInstance
  let : FirstCountableTopology (holomorphicFunctions U) :=
    TopologicalSpace.Subtype.firstCountableTopology _
  let : IsUniformAddGroup C(U, ℂ) := by
    let j : C(U, ℂ) →+ (U →ᵤ[{K | IsCompact K}] ℂ) :=
      ⟨⟨ContinuousMap.toUniformOnFunIsCompact, rfl⟩, fun _ _ => rfl⟩
    exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformAddGroup j
  let : IsUniformAddGroup (holomorphicFunctions U) :=
    (holomorphicFunctions U).toAddSubgroup.isUniformAddGroup
  let : CompleteSpace (holomorphicFunctions U) := (isClosed_holomorphicFunctions hU).completeSpace_coe
  let u : ℕ → (I → holomorphicFunctions U) →L[ℂ] ℂ := fun n => {
    toFun := fun f => c n (fun i => (f i).val (z n))
    map_add' := fun f g => map_add (c n) (fun i => (f i).val (z n)) (fun i => (g i).val (z n))
    map_smul' := fun a f => map_smul (c n) a (fun i => (f i).val (z n))
    cont := (c n).continuous_of_finiteDimensional.comp (continuous_pi fun i =>
      (continuous_eval_const _).comp (continuous_subtype_val.comp (continuous_apply i))) }
  refine uniform_eventual_kernel (E := I → holomorphicFunctions U) u ?_
  let x : ℕ → Fin d → ℂ := fun n => (z n).val - p.val
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa only [x, Function.comp_apply, sub_self] using
      (continuous_subtype_val.continuousAt.tendsto.comp hz).sub_const p.val
  let S := eventualRelations x hx c
  let T := fun (f : I → holomorphicFunctions U) (i : I) =>
    analyticTaylor (analyticAt_of_differentiableOn hU (f i).property p.property)
  have he : {f | ∀ᶠ n in atTop, u n f = 0} = {f | S.mkQ (T f) = 0} := by
    ext f
    rw [mem_ofPred_eq, mem_ofPred_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (∀ᶠ n in atTop, u n f = 0) ↔ ∀ᶠ n in atTop, c n (fun i => eval (T f i).val (x n)) = 0
    have ha : ∀ᶠ n in atTop, ∀ i, eval (T f i).val (x n) = (f i).val (z n) := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [hx.eventually (eval_analyticTaylor
        (analyticAt_of_differentiableOn hU (f i).property p.property))] with n hn
      exact hn.trans (by rw [show p.val + x n = (z n).val by unfold x; abel,
        extendZero_of_mem _ (z n).property])
    apply eventually_congr
    filter_upwards [ha] with n hn
    rw [funext hn]
    rfl
  rw [he]
  exact isClosed_linearRelation_of_continuous_coeff S.mkQ T fun i a =>
    (continuous_holomorphicTaylorCoeff hU p a).comp (continuous_apply i)

end Langlands.Analysis.SeveralComplex
