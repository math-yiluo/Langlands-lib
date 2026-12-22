import Langlands.Stabilization.Geometric.EpsilonProducts

/-! # Placewise linear operations on the global epsilon maps -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Stabilization.Ordinary.TestRestrictions

universe u v w t r z k

namespace Langlands.Stabilization.Geometric

variable {V : Type u} [Fintype V] {X : V → Type v} {Y : V → Type w}
  (L : ∀ i, (X i → ℂ) →ₗ[ℂ] (Y i → ℂ))

private def fullEvaluation (X : V → Type v) :
    ProductEvaluation (orbitalProduct (fun i : V => (LinearMap.id : Module.End ℂ (X i → ℂ)))) X where
  atPlace _ := LinearMap.id
  faithful _ := Function.injective_id
  evaluate := LinearMap.id
  product _ _ := rfl

/-- A linear extension of placewise application of `L` on the span of products.
Only the restriction to that span will be used. -/
def productTransform : ((∀ i, X i) → ℂ) →ₗ[ℂ] ((∀ i, Y i) → ℂ) :=
  if _ : ∀ i, Nonempty (X i) then (fullEvaluation X).extend (orbitalProduct L) else 0

theorem productTransform_prod (f : ∀ i, X i → ℂ) :
    productTransform L (fun x => ∏ i, f i (x i)) = fun y => ∏ i, L i (f i) (y i) := by
  unfold productTransform
  split_ifs with h
  · exact (fullEvaluation X).extend_product (orbitalProduct L) f
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : f i = 0 := funext fun x => (hi ⟨x⟩).elim
    funext y
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, map_zero]; rfl)).symm

theorem productTransform_single (v : V) (a : X v → ℂ) (b : ∀ i, X i → ℂ) :
    productTransform L (fun x => a (x v) * ∏ i ∈ Finset.univ.erase v, b i (x i)) =
      fun y => L v a (y v) * ∏ i ∈ Finset.univ.erase v, L i (b i) (y i) := by
  have e : (fun x : ∀ i, X i => a (x v) * ∏ i ∈ Finset.univ.erase v, b i (x i)) =
      (fun x => ∏ i, Function.update b v a i (x i)) := by
    funext x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [e, productTransform_prod]
  funext y
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

variable (s : Finset V) (E : ∀ v : s, Submodule ℂ (X v → ℂ))
  (B : ∀ i, Submodule ℂ (X i → ℂ))

/-- Every product of local images lifts to a product of representatives,
including the case of a sum with varying distinguished coordinate. -/
theorem map_singlePlaceSpan :
    (singlePlaceSpan s E B).map (productTransform L) =
      singlePlaceSpan s (fun v => (E v).map (L v)) (fun i => (B i).map (L i)) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨v, a, b, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, productTransform_single]
    exact Submodule.subset_span ⟨v, ⟨_, a.val, a.property, rfl⟩,
      fun i => ⟨_, (b i).val, (b i).property, rfl⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, ⟨_, a, ha, rfl⟩, b, rfl⟩
    choose f hf he using fun i => (Submodule.mem_map.mp (b i).property)
    refine ⟨_, Submodule.subset_span ⟨v, ⟨a, ha⟩, fun i => ⟨f i, hf i⟩, rfl⟩, ?_⟩
    rw [productTransform_single]
    simp only [he]

variable {H : V → Type t} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (J : ∀ i, Submodule ℂ (H i)) (a : ∀ v : s, J v →ₗ[ℂ] (X v → ℂ))
  (b : ∀ i, H i →ₗ[ℂ] (X i → ℂ))

theorem productTransform_epsilonFormula (f : ∀ i, H i) :
    productTransform L (epsilonFormula s J a b f) =
      epsilonFormula s J (fun v => (L v).comp (a v)) (fun i => (L i).comp (b i)) f := by
  let term (v : s) : (∀ i, X i) → ℂ := if h : f v ∈ J v then
    fun x => a v ⟨f v, h⟩ (x v) * ∏ i ∈ Finset.univ.erase v.val, b i (f i) (x i) else 0
  have e : epsilonFormula s J a b f = ∑ v : s, term v := by
    funext x
    rw [epsilonFormula, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro v _
    unfold term
    split_ifs <;> rfl
  rw [e, map_sum]
  funext y
  rw [Finset.sum_apply, epsilonFormula]
  apply Finset.sum_congr rfl
  intro v _
  unfold term
  split_ifs
  · exact congrFun (productTransform_single L v.val _ (fun i => b i (f i))) y
  · rw [map_zero]; rfl

variable {T : Type r} [AddCommGroup T] [Module ℂ T] {U : V → Type z} [∀ i, Nonempty (U i)]
  {p : MultilinearMap ℂ H T} (D : ProductEvaluation p U)

theorem ProductEvaluation.transform_epsilon (x : globalZero p Set.univ J) :
    productTransform L (D.epsilon s J a b x) =
      D.epsilon s J (fun v => (L v).comp (a v)) (fun i => (L i).comp (b i)) x := by
  suffices h : (productTransform L).comp (D.epsilon s J a b) =
      D.epsilon s J (fun v => (L v).comp (a v)) (fun i => (L i).comp (b i)) from
    DFunLike.congr_fun h x
  apply ProductEvaluation.ext_products
  intro f hf
  change productTransform L (D.epsilonExtension s J a b (p f)) = D.epsilonExtension _ _ _ _ (p f)
  rw [funext (D.epsilonExtension_product s J a b f (fun v h => (h (hf v trivial)).elim)),
    productTransform_epsilonFormula]
  exact (funext (D.epsilonExtension_product s J _ _ f (fun v h => (h (hf v trivial)).elim))).symm

variable {S : V → Type k} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
  (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
  (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
  (c : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ] (X v → ℂ))

include hq in
theorem ProductEvaluation.transform_unstableEpsilon
    (hb : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (x : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T)) :
    productTransform L (D.unstableEpsilon s J b σ q c x) =
      D.unstableEpsilon s J (fun i => (L i).comp (b i)) σ q (fun v => (L v).comp (c v)) x := by
  suffices h : (productTransform L).comp (D.unstableEpsilon s J b σ q c) =
      D.unstableEpsilon s J (fun i => (L i).comp (b i)) σ q (fun v => (L v).comp (c v)) from
    DFunLike.congr_fun h x
  apply unstable_ext J σ q hq
  intro f hf hu
  rw [LinearMap.comp_apply, funext (D.unstableEpsilon_product s J b σ q hq c hb f hf hu),
    productTransform_epsilonFormula]
  refine (funext (D.unstableEpsilon_product s J _ σ q hq _ ?_ f hf hu)).symm
  intro i t ht
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp (hb i ht), map_zero]

end Langlands.Stabilization.Geometric
