import Langlands.Representation.Archimedean.RelativeCohomologyLocallyFiniteSum
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # The trace on a locally finite cohomology decomposition -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open scoped DirectSum TensorProduct

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section DirectSum

variable {T A : Type*} [DecidableEq T] [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
  {V : T → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
  (e : (⨁ t, V t) ≃ₗ[ℂ] A) (B : A →ₗ[ℂ] A) (BT : ∀ t, V t →ₗ[ℂ] V t)

private theorem trace_hasSum_of_linearDirectSum
    (hB : ∀ t v, B (e (DirectSum.lof ℂ T V t v)) = e (DirectSum.lof ℂ T V t (BT t v))) :
    HasSum (fun t => LinearMap.trace ℂ (V t) (BT t)) (LinearMap.trace ℂ A B) := by
  classical
  let inc (t : T) := e.toLinearMap.comp (DirectSum.lof ℂ T V t)
  let pr (t : T) := (DirectSum.component ℂ T V t).comp e.symm.toLinearMap
  have hpi (t : T) (v : V t) : pr t (inc t v) = v := by
    change DirectSum.component ℂ T V t (e.symm (e (DirectSum.lof ℂ T V t v))) = v
    rw [e.symm_apply_apply, DirectSum.component.lof_self]
  let : ∀ t, Module.Finite ℂ (V t) := fun t =>
    Module.Finite.of_injective (inc t) (Function.LeftInverse.injective (hpi t))
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℂ A)
  let S := s.biUnion fun a => (e.symm a).support
  have hz (t : T) (ht : t ∉ S) : pr t = 0 := by
    apply LinearMap.ext_on hs
    intro a ha
    change (e.symm a) t = 0
    exact DFinsupp.notMem_support_iff.mp fun hat => ht (Finset.mem_biUnion.mpr ⟨a, ha, hat⟩)
  have hsum (a : A) : ∑ t ∈ S, inc t (pr t a) = a := by
    let b := e.symm a
    have hS : b.support ⊆ S := by
      intro t ht
      by_contra ht'
      exact (DFinsupp.mem_support_iff.mp ht) (LinearMap.congr_fun (hz t ht') a)
    calc
      ∑ t ∈ S, inc t (pr t a) = ∑ t ∈ b.support, inc t (pr t a) :=
        (Finset.sum_subset hS (fun t _ ht => by
          have hp : pr t a = 0 := DFinsupp.notMem_support_iff.mp ht
          rw [hp, map_zero])).symm
      _ = e (∑ t ∈ b.support, DirectSum.of V t (b t)) := by
        simp only [map_sum, inc, pr, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of]
        rfl
      _ = a := (congrArg e (DirectSum.sum_support_of b)).trans (e.apply_symm_apply a)
  have hdecomp : B = ∑ t ∈ S, (inc t).comp ((BT t).comp (pr t)) := by
    apply LinearMap.ext
    intro a
    calc
      B a = B (∑ t ∈ S, inc t (pr t a)) := congrArg B (hsum a).symm
      _ = _ := by
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun t _ => hB t (pr t a)
  have htrace : LinearMap.trace ℂ A B = ∑ t ∈ S, LinearMap.trace ℂ (V t) (BT t) := by
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    congr 1
    exact LinearMap.ext fun v => congrArg (BT t) (hpi t v)
  rw [htrace]
  apply hasSum_sum_of_ne_finset_zero
  intro t ht
  have hv (v : V t) : v = 0 := by
    rw [← hpi t v, hz t ht, LinearMap.zero_apply]
  let : Subsingleton (V t) := ⟨fun x y => (hv x).trans (hv y).symm⟩
  rw [show BT t = 0 from Subsingleton.elim _ _, map_zero]

end DirectSum

section Cohomology

variable {K L A E T : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup E] [Module ℂ E] [DecidableEq T]
  {V : T → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
  (pair : HarishChandraPair K L)
  {κ : Representation ℂ K A} {δ : L →ₗ⁅ℂ⁆ Module.End ℂ A}
  {κT : ∀ t, Representation ℂ K (V t)} {δT : ∀ t, L →ₗ⁅ℂ⁆ Module.End ℂ (V t)}
  (d : LocallyFiniteDecomposition (T := T) (N := V) κ δ κT δT)
  (κE : Representation ℂ K E) (δE : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (B : coefficientIntertwiners κ δ κ δ) (BT : ∀ t, coefficientIntertwiners (κT t) (δT t) (κT t) (δT t))
  (i : ℕ) [hfin : Module.Finite ℂ (pair.tensorCohomology κ δ κE δE i)]
  (hB : ∀ t x, B.val ((d.inclusion t).val x) = (d.inclusion t).val ((BT t).val x))

include hB in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The trace in finite-dimensional relative cohomology is the sum of the
traces of the induced operators on the locally finite coefficient summands. -/
theorem trace_tensorCohomology_hasSum_of_locallyFiniteDecomposition :
    HasSum (fun t => LinearMap.trace ℂ _
      (pair.cohomologyMap (tensorRightCoefficientIntertwiners κE δE (BT t)) i))
      (LinearMap.trace ℂ _ (pair.cohomologyMap (tensorRightCoefficientIntertwiners κE δE B) i)) := by
  let H := pair.tensorCohomology κ δ κE δE i
  let Ht := fun t => pair.tensorCohomology (κT t) (δT t) κE δE i
  let e : (⨁ t, Ht t) ≃ₗ[ℂ] H := d.tensorCohomologyEquivDirectSum pair κE δE i
  let B₀ := pair.cohomologyMap (tensorRightCoefficientIntertwiners κE δE B) i
  let B₁ := fun t => pair.cohomologyMap (tensorRightCoefficientIntertwiners κE δE (BT t)) i
  suffices hh : ∀ t (v : Ht t), B₀ (e (DirectSum.lof ℂ T Ht t v)) =
      e (DirectSum.lof ℂ T Ht t (B₁ t v)) by
    let groupH : AddCommGroup H := inferInstanceAs (AddCommGroup (pair.tensorCohomology κ δ κE δE i))
    let moduleH : Module ℂ H := inferInstanceAs (Module ℂ (pair.tensorCohomology κ δ κE δE i))
    let groupHt (t : T) : AddCommGroup (Ht t) :=
      inferInstanceAs (AddCommGroup (pair.tensorCohomology (κT t) (δT t) κE δE i))
    let moduleHt (t : T) : Module ℂ (Ht t) :=
      inferInstanceAs (Module ℂ (pair.tensorCohomology (κT t) (δT t) κE δE i))
    have h := @trace_hasSum_of_linearDirectSum T H _ groupH moduleH hfin Ht groupHt moduleHt e B₀ B₁ hh
    change HasSum (fun t => LinearMap.trace ℂ (Ht t) (B₁ t)) (LinearMap.trace ℂ H B₀)
    exact h
  intro t v
  let inc := tensorRightCoefficientIntertwiners κE δE (d.inclusion t)
  let a := tensorRightCoefficientIntertwiners κE δE B
  let b := tensorRightCoefficientIntertwiners κE δE (BT t)
  have hcomm : coefficientIntertwinersComp inc a = coefficientIntertwinersComp b inc := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro x w
    change B.val ((d.inclusion t).val x) ⊗ₜ w = (d.inclusion t).val ((BT t).val x) ⊗ₜ w
    rw [hB t]
  have h := (pair.cohomologyMap_comp inc a i).symm.trans
    ((congrArg (fun f => pair.cohomologyMap f i) hcomm).trans (pair.cohomologyMap_comp b inc i))
  calc
    (pair.cohomologyMap a i) (e (DirectSum.lof ℂ T _ t v)) =
        (pair.cohomologyMap a i) (pair.cohomologyMap inc i v) :=
      congrArg (pair.cohomologyMap a i) (d.tensorCohomologyEquivDirectSum_lof (P := pair) κE δE i t v)
    _ = (pair.cohomologyMap inc i) (pair.cohomologyMap b i v) :=
      LinearMap.congr_fun h v
    _ = e (DirectSum.lof ℂ T _ t (pair.cohomologyMap b i v)) :=
      (d.tensorCohomologyEquivDirectSum_lof (P := pair) κE δE i t _).symm

end Cohomology

end Langlands.Archimedean.HarishChandraPair
