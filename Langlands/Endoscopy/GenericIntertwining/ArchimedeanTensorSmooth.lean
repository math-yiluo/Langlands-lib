import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviSmooth
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothDensity

/-! # Smooth vectors and the Hilbert tensor maps of the Levi -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LeviSmooth

open Langlands.RealReductive Langlands.Archimedean HilbertRepresentation HilbertSmooth
open scoped _root_.InnerProductSpace

universe u v w x b b' u'

variable {ι : Type x} [Fintype ι] {G : ι → Type u} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {A : Type b} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] (R : RealReductiveGroup A M)
  {B : ι → Type b'} [∀ i, Ring (B i)] [∀ i, Algebra ℝ (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  [∀ i, TopologicalSpace (B i)] [∀ i, IsModuleTopology ℝ (B i)]
  (S : ∀ i, RealReductiveGroup (B i) (G i))
  {π : HilbertRepresentation.{v,w} M} {τ : ∀ i, HilbertRepresentation.{u,u'} (G i)}
  (e : (∀ i, G i) ≃ₜ* M)
  (T : TensorRealization (π.restrictHom e.toMulEquiv.toMonoidHom e.continuous) τ)

local notation "V" => HilbertSmooth R π
local notation "E" => (fun i => HilbertSmooth (S i) (τ i))
local notation "jV" => derivative R π []
local notation "jE" => (fun i => derivative (S i) (τ i) [])

/-- Read the Hilbert tensor map in the original representation space. -/
abbrev hilbertMap : ContinuousMultilinearMap ℂ (fun i => (τ i).Space) π.Space := T.map

omit [∀ i, IsTopologicalGroup (G i)] [IsTopologicalGroup M] in
theorem hilbertMap_action (g : M) (z : ∀ i, (τ i).Space) :
    π.action g (hilbertMap e T z) = hilbertMap e T fun i => (τ i).action (e.symm g i) (z i) := by
  have h := T.map_action (e.symm g) z
  change π.action (e (e.symm g)) (hilbertMap e T z) = _ at h
  rw [e.apply_symm_apply] at h
  exact h

omit [Fintype ι] in
private theorem update_val [DecidableEq ι] (z : ∀ i, E i) (i : ι) (x : E i) :
    (fun j => jE j (Function.update z i x j)) = Function.update (fun j => jE j (z j)) i (jE i x) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

private theorem lift_tensor :
    ∃ f : C((∀ i, E i), V), ∀ z, jV (f z) = hilbertMap e T (fun i => jE i (z i)) := by
  classical
  refine lift_family R π (ι := ι) _ ((hilbertMap e T).cont.comp
    (continuous_pi fun i => (jE i).continuous.comp (continuous_apply i))) ?_
  intro X
  have paths (i : ι) : ∃ Y : (S i).lieAlgebra, ∀ t : ℝ,
      e.symm (R.exp (t • X)) i = (S i).exp (t • Y) :=
    map_path (S i) R ((Pi.evalMonoidHom G i).comp e.symm.toMulEquiv.toMonoidHom)
      ((continuous_apply i).comp e.symm.continuous) X
  choose Y hY using paths
  let D (i : ι) : C((∀ i, E i), (∀ i, E i)) :=
    ⟨fun z => Function.update z i (operator (S i) (τ i) (Y i) (z i)),
      continuous_id.update i ((continuous_operator (S i) (τ i) (Y i)).comp (continuous_apply i))⟩
  refine ⟨D, fun z => ?_⟩
  let y := fun i => jE i (z i)
  let a := fun (t : ℝ) i => (τ i).action ((S i).exp (t • Y i)) (y i)
  let d := fun i => jE i (operator (S i) (τ i) (Y i) (z i))
  have ha : HasDerivAt a d 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi := hasDerivAt_action_exp_smul (τ i)
      (hasLieDerivativeFrechet_of_mem (toSmooth (S i) (τ i) (z i)).2 (Y i)) 0
    rw [zero_smul, (S i).exp_zero, map_one] at hi
    exact hi
  have ha0 : a 0 = y := by funext i; simp [a, (S i).exp_zero]
  have hd := (((hilbertMap e T).hasFDerivAt (a 0)).restrictScalars ℝ).comp_hasDerivAt 0 ha
  rw [ha0, ContinuousLinearMap.coe_restrictScalars', ContinuousMultilinearMap.linearDeriv_apply] at hd
  simp only [hilbertMap_action, hY, D, ContinuousMap.coe_mk, update_val]
  exact hd

/-- The tensor map of the smooth factor spaces with values in the smooth Levi space. -/
def tensor : ContinuousMultilinearMap ℂ E V where
  toFun := (lift_tensor R S e T).choose
  map_update_add' := by
    intro _ z i x y
    apply (toSmooth R π).injective
    apply Subtype.ext
    change jV ((lift_tensor R S e T).choose _) = jV (_ + _)
    simp only [map_add, (lift_tensor R S e T).choose_spec, update_val,
      ContinuousMultilinearMap.map_update_add]
  map_update_smul' := by
    intro _ z i c x
    apply (toSmooth R π).injective
    apply Subtype.ext
    change jV ((lift_tensor R S e T).choose _) = jV ((_ : ℂ) • _)
    simp only [map_smul, (lift_tensor R S e T).choose_spec, update_val,
      ContinuousMultilinearMap.map_update_smul]
  cont := (lift_tensor R S e T).choose.continuous

theorem tensor_val (z : ∀ i, E i) :
    jV (tensor R S e T z) = hilbertMap e T (fun i => jE i (z i)) :=
  (lift_tensor R S e T).choose_spec z

theorem tensor_action (g : M) (z : ∀ i, E i) :
    action R π g (tensor R S e T z) =
      tensor R S e T (fun i => action (S i) (τ i) (e.symm g i) (z i)) := by
  apply (toSmooth R π).injective
  apply Subtype.ext
  change jV (action R π g _) = jV (tensor R S e T _)
  simp only [derivative_nil_action, tensor_val, hilbertMap_action]

/-- Smooth pure tensors span a dense subspace for the topology of all Lie derivatives. -/
theorem dense_tensor :
    Dense (Submodule.span ℂ (Set.range (tensor R S e T)) : Set V) := by
  let D := Submodule.span ℂ (Set.range (tensor R S e T))
  apply dense_of_invariant R π D
  · have hd (i : ι) : DenseRange (fun z : E i => jE i z) := by
      refine (dense_harishChandraSpace (S i) (τ i).toFrechet).mono ?_
      intro y hy
      exact ⟨(toSmooth (S i) (τ i)).symm ⟨y, hy.2⟩, rfl⟩
    let L := D.map (jV).toLinearMap
    change Dense (L : Set π.Space)
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    refine T.eq_top_of_map_mem L.topologicalClosure L.isClosed_topologicalClosure fun y => ?_
    refine (DenseRange.piMap hd).induction_on
      (p := fun x => hilbertMap e T x ∈ L.topologicalClosure) y
      (L.isClosed_topologicalClosure.preimage (hilbertMap e T).cont) fun z => ?_
    apply L.le_topologicalClosure
    exact ⟨tensor R S e T z, Submodule.subset_span (Set.mem_range_self z), tensor_val R S e T z⟩
  · intro g z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      rw [tensor_action]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => rw [map_zero]; exact D.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact D.add_mem hx hy
    | smul c _ _ hx => rw [map_smul]; exact D.smul_mem c hx

/-- Contract against arbitrary fixed Hilbert vectors in all other slots. The
adjoint of the slice map preserves smoothness in the remaining slot. -/
theorem contract [DecidableEq ι] (hπ : π.IsUnitary) (hτ : ∀ i, (τ i).IsUnitary)
    (y : ∀ i, (τ i).Space) (i : ι) :
    ∃ C : V →L[ℂ] E i, ∀ x, jE i (C x) = (T.slice y i).adjoint (jV x) := by
  let p := e.toMulEquiv.toMonoidHom.comp (MonoidHom.mulSingle G i)
  have hp : Continuous p := e.continuous.comp (continuous_mulSingle i)
  let U : boundedIntertwiners (τ i).action (π.action.comp p) :=
    ⟨T.slice y i, fun g z => (T.slice_action y i g z).symm⟩
  have hu := adjoint_mem_boundedIntertwiners (τ i).action (π.action.comp p) (hτ i)
    (fun g => hπ (p g)) U
  refine transport R π (S i) (τ i) U.val.adjoint ?_
  intro X
  obtain ⟨Y, hY⟩ := map_path R (S i) p hp X
  refine ⟨Y, 0, fun t v => ?_⟩
  rw [smul_zero, Complex.exp_zero, one_smul, ← hY]
  exact (hu _ v).symm

/-- A nonvanishing pure tensor of unitary factors is smooth exactly when each
of its factors is smooth. -/
theorem smooth_iff (hπ : π.IsUnitary) (hτ : ∀ i, (τ i).IsUnitary)
    (y : ∀ i, (τ i).Space) (hy : ∀ i, y i ≠ 0) :
    hilbertMap e T y ∈ smoothVectorsFrechet R π.toFrechet ↔
      ∀ i, y i ∈ smoothVectorsFrechet (S i) (τ i).toFrechet := by
  classical
  constructor
  · intro h i
    let c := ∏ j ∈ Finset.univ.erase i, ⟪y j, y j⟫_ℂ
    have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => inner_self_ne_zero.mpr (hy j)
    have ht : (T.slice y i).adjoint (hilbertMap e T y) = c • y i := by
      apply ext_inner_left ℂ
      intro z
      erw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
      have hsl := T.inner_slice y i z (y i)
      erw [show T.slice y i (y i) = hilbertMap e T y from by
        erw [TensorRealization.slice_apply, Function.update_eq_self]; rfl] at hsl
      exact hsl
    obtain ⟨C, hC⟩ := contract R S e T hπ hτ y i
    let x := (toSmooth R π).symm ⟨hilbertMap e T y, h⟩
    have hh : jE i (c⁻¹ • C x) = y i := by
      rw [map_smul, hC, show jV x = hilbertMap e T y from rfl, ht, inv_smul_smul₀ hc]
    rw [← hh]
    exact (toSmooth (S i) (τ i) _).property
  · intro h
    let z : ∀ i, E i := fun i => (toSmooth (S i) (τ i)).symm ⟨y i, h i⟩
    have hz : jV (tensor R S e T z) = hilbertMap e T y := tensor_val R S e T z
    rw [← hz]
    exact (toSmooth R π _).property

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LeviSmooth
