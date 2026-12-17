import Langlands.Covering.KazhdanPatterson.KPJointOpenProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Simultaneous tail invariants and compression -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.TraceFormula.RestrictedTensor Filter
open scoped _root_.Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Product
variable {I : Type} [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (π : (∀ i, G i) →* E →L[ℂ] E)

/-- Finite truncations converge coordinatewise, so single-place invariance suffices. -/
theorem kpJointTailFixed_iff (x : E) (hc : Continuous fun g => π g x) :
    x ∈ fixedSubspace π ↔ ∀ i (g : G i), π (Pi.mulSingle i g) x = x := by
  refine ⟨fun h i g => h _, fun h u => ?_⟩
  let t (s : Finset I) (i : I) : G i := if i ∈ s then u i else 1
  have ht : Tendsto t atTop (𝓝 u) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop {i}] with s hs
    exact ite_eq_left (hs (Finset.mem_singleton_self i))
  have hf (s : Finset I) : π (t s) x = x := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show t ∅ = 1 by funext i; simp [t],map_one]
      rfl
    | @insert i s hi ih =>
      have he : t (insert i s) = Pi.mulSingle i (u i) * t s := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [t,hi]
        · simp [t,hj]
      rw [he,map_mul,mul_apply_eq_comp,ih,h]
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht)
    (tendsto_nhds_of_eventually_eq (Eventually.of_forall hf))
end Product

variable {U : Type} [Group U] (τ : U →* E →L[ℂ] E) (M : Submodule ℂ E)

/-- The part of a subspace invariant pointwise under the outside action. -/
def kpJointTailSpace : Submodule ℂ E := M ⊓ fixedSubspace τ

namespace kpJointTailSpace
variable [CompleteSpace E] [M.HasOrthogonalProjection]
    (hn : ∀ g x, ‖τ g x‖ = ‖x‖) (hm : ∀ g, ∀ x ∈ M, τ g x ∈ M)
    (B : E →L[ℂ] E) (hb : ∀ g, Commute B (τ g))

include hn hb in
theorem commute : Commute B (fixedProjection τ) := by
  refine comp_fixedProjection_of_commute (τ := τ) B (ContinuousLinearMap.adjoint B)
    (fun x y => (B.adjoint_inner_right x y).symm) (fun g => (hb g).eq) ?_
  intro g
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
    inner_act_left hn]
  rw [show B (τ g⁻¹ y) = τ g⁻¹ (B y) from DFunLike.congr_fun (hb g⁻¹).eq y]

include hn hm in
omit [CompleteSpace E] in
private theorem preserve (g : U) : Commute M.starProjection (τ g) :=
  (comp_starProjection_of_adjoint M (τ g) (τ g⁻¹) (inner_act_left hn g) (hm g) (hm g⁻¹)).symm

variable (X : Submodule ℂ E) [X.HasOrthogonalProjection] (he : X = kpJointTailSpace τ M)
include hn hm he in
theorem projection : X.starProjection = M.starProjection * fixedProjection τ := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [he]
    refine ⟨M.starProjection_apply_mem _, fun g => ?_⟩
    exact (DFunLike.congr_fun (preserve τ M hn hm g).symm.eq _).trans
      (congrArg M.starProjection (fixedProjection_mem τ x g))
  · intro y hy
    rw [he] at hy
    rw [← sub_add_sub_cancel x (fixedProjection τ x),inner_add_left,
      Submodule.starProjection_inner_eq_zero (fixedProjection τ x) y hy.1,add_zero]
    exact Submodule.starProjection_inner_eq_zero x y hy.2

include hn hm he hb in
/-- The tail average need be taken only once in a two-sided compression. -/
theorem compression : X.starProjection * B * X.starProjection =
    fixedProjection τ * (M.starProjection * B * M.starProjection) := by
  have hp := commute τ hn M.starProjection (preserve τ M hn hm)
  have hc := (hp.mul_left (commute τ hn B hb)).mul_left hp
  have hi : fixedProjection τ * fixedProjection τ = fixedProjection τ := fixedProjection_idem τ
  rw [projection τ M hn hm X he, hp.eq, mul_assoc (fixedProjection τ),
    mul_assoc (fixedProjection τ), ← hp.eq, ← mul_assoc (M.starProjection * B), hc.eq, ← mul_assoc, hi]

end kpJointTailSpace
end Langlands.KazhdanPatterson
