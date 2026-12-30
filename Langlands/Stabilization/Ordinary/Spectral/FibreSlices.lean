import Langlands.Representation.TensorProduct.ProductFunctionEvaluation
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Complex.Basic

/-! Uniform product expansions from finite-dimensional slices of a family. -/

noncomputable section
set_option autoImplicit false

open scoped Classical TensorProduct
open Module

namespace Langlands.Stabilization.Ordinary.Spectral

universe u

variable {V : Type*} [Fintype V] [DecidableEq V] {Y : V → Type*}
    [∀ v, TopologicalSpace (Y v)] {X : Type*}

/-- The slice in a single coordinate admits parameters in a space of fixed dimension.
The map from parameters to functions can vary with the base point and have a kernel. -/
structure FibreSlices (f : X → (∀ v, Y v) → ℂ) where
  E : V → Type u
  [add : ∀ v, AddCommGroup (E v)]
  [module : ∀ v, Module ℂ (E v)]
  [finite : ∀ v, FiniteDimensional ℂ (E v)]
  evaluate : X → ∀ v, E v →ₗ[ℂ] C(Y v, ℂ)
  slice : ∀ x v y, ∃ a, ⇑(evaluate x v a) = fun z => f x (Function.update y v z)

namespace FibreSlices

attribute [local instance] add module finite

variable {f : X → (∀ v, Y v) → ℂ} (S : FibreSlices.{u} f)

/-- Add slice descriptions without requiring disjoint images. -/
def sum {I : Type*} [Fintype I] {g : I → X → (∀ v, Y v) → ℂ}
    (A : ∀ i, FibreSlices.{u} (g i)) : FibreSlices (fun x y => ∑ i, g i x y) where
  E v := ∀ i, (A i).E v
  evaluate x v := ∑ i, ((A i).evaluate x v).comp (LinearMap.proj i)
  slice x v y := by
    choose a ha using fun i => (A i).slice x v y
    refine ⟨a,funext fun z => ?_⟩
    rw [LinearMap.sum_apply, ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrFun (ha i) z

def evaluation (x : X) (v : V) : S.E v →ₗ[ℂ] (Y v → ℂ) :=
  (ContinuousMap.coeFnLinearMap ℂ).comp (S.evaluate x v)

/-- Lift from the actual spaces of functions to the fixed parameter spaces. -/
theorem lift (x : X) :
    ∃ t : ⨂[ℂ] v, S.E v, functionTensorEvaluation (S.evaluation x) t = f x := by
  let P (v : V) := LinearMap.range (S.evaluation x v)
  have : ∀ v, FiniteDimensional ℂ (P v) := fun v => by unfold P; infer_instance
  let e := fun v => (LinearMap.id : (Y v → ℂ) →ₗ[ℂ] (Y v → ℂ))
  have hs : ∀ v y, ∃ a : P v, e v a.val = fun z => f x (Function.update y v z) := by
    intro v y
    obtain ⟨a,ha⟩ := S.slice x v y
    exact ⟨⟨_,a,rfl⟩,ha⟩
  obtain ⟨t,ht⟩ := exists_tensor_of_finiteDimensional_slices e (fun _ => Function.injective_id)
    P (f x) hs
  rw [← ht]
  change functionTensorEvaluation e (PiTensorProduct.map (fun v => (P v).subtype) t) ∈
    LinearMap.range (functionTensorEvaluation (S.evaluation x))
  rw [functionTensorEvaluation_map]
  clear ht
  induction t using PiTensorProduct.induction_on with
  | add t t' ht ht' => rw [map_add]; exact Submodule.add_mem _ ht ht'
  | smul_tprod c a =>
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    choose b hb using fun v => (a v).property
    refine ⟨PiTensorProduct.tprod ℂ b,funext fun y => ?_⟩
    rw [functionTensorEvaluation_tprod, functionTensorEvaluation_tprod]
    exact Finset.prod_congr rfl fun v _ => congrFun (hb v) (y v)

abbrev Indices := ∀ v, Fin (finrank ℂ (S.E v))

abbrev size := Fintype.card S.Indices

/-- Use the same tensor basis at every base point. -/
def factor (x : X) (i : Fin S.size) (v : V) : C(Y v, ℂ) :=
  S.evaluate x v (finBasis ℂ (S.E v) ((Fintype.equivFin S.Indices).symm i v))

theorem expansion : ∃ w : X → Fin S.size → ℂ, ∀ x y,
    f x y = ∑ i, w x i * ∏ v, S.factor x i v (y v) := by
  choose t ht using S.lift
  let B := (Basis.piTensorProduct (fun v => finBasis ℂ (S.E v))).reindex
    (Fintype.equivFin S.Indices)
  refine ⟨fun x i => B.repr (t x) i,fun x y => ?_⟩
  rw [← ht x]
  conv_lhs => rw [← B.sum_repr (t x), map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  unfold B
  rw [Basis.reindex_apply, Basis.piTensorProduct_apply, functionTensorEvaluation_tprod]
  rfl

end FibreSlices
end Langlands.Stabilization.Ordinary.Spectral
