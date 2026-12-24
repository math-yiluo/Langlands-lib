import Langlands.Stabilization.Geometric.ProductTransform
import Langlands.Endoscopy.Weighted.OrbitalGerm
import Mathlib.Order.Filter.Pi
import Mathlib.Order.Filter.Germ.Basic

/-! # Products of linear forms supported on local germs -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Classical

universe u v w t

namespace Langlands.Stabilization.Geometric.GermTensor

variable {V : Type u} [Fintype V] {X : V → Type v}
    {H : V → Type w} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]

private theorem factor {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (p : A →ₗ[ℂ] B) (q : A →ₗ[ℂ] ℂ)
    (h : LinearMap.ker p ≤ LinearMap.ker q) :
    ∃ d : B →ₗ[ℂ] ℂ, ∀ a, d (p a) = q a := by
  let k := ((LinearMap.ker p).liftQ q h).comp p.quotKerEquivRange.symm.toLinearMap
  obtain ⟨d, hd⟩ := k.exists_extend
  refine ⟨d, fun a => ?_⟩
  change (d.comp (LinearMap.range p).subtype) ⟨p a, a, rfl⟩ = _
  rw [hd]
  simp only [k, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg ((LinearMap.ker p).liftQ q h)
    (LinearMap.quotKerEquivRange_symm_apply_image p a ⟨a,rfl⟩)

/-- Passing a scalar function to its germ as a complex linear map. -/
def toGerm {Y : Type*} (L : Filter Y) : (Y → ℂ) →ₗ[ℂ] Germ L ℂ where
  toFun f := Germ.ofFun f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (L : ∀ i, Filter (X i)) (r : ∀ i, H i →ₗ[ℂ] (X i → ℂ)) (d : ∀ i, H i →ₗ[ℂ] ℂ)

/-- Each local linear form kills every representative vanishing near its support. -/
def Local : Prop := ∀ i (f : H i), (∀ᶠ x in L i, r i f x = 0) → d i f = 0

/-- On any rectangle of filter sets the product of the local forms can be
evaluated on restrictions of pure products. -/
theorem on_rectangle (h : Local L r d) (S : ∀ i, Set (X i)) (hS : ∀ i, S i ∈ L i) :
    ∃ D : ((∀ i, ↥(S i)) → ℂ) →ₗ[ℂ] ℂ, ∀ f : ∀ i, H i,
      D (fun x => ∏ i, r i (f i) (x i)) = ∏ i, d i (f i) := by
  let p : ∀ i, H i →ₗ[ℂ] (↥(S i) → ℂ) := fun i =>
    LinearMap.pi fun x => (LinearMap.proj x.val).comp (r i)
  have hk (i : V) : LinearMap.ker (p i) ≤ LinearMap.ker (d i) := by
    intro f hf
    apply h i f
    exact Filter.mem_of_superset (hS i) fun x hx => congrFun (LinearMap.mem_ker.mp hf) ⟨x,hx⟩
  choose a ha using fun i => factor (p i) (d i) (hk i)
  let b := fun i => LinearMap.pi (fun _ : Unit => a i)
  refine ⟨(LinearMap.proj (fun _ => ())).comp (productTransform b), fun f => ?_⟩
  change productTransform b (fun x => ∏ i, p i (f i) (x i)) _ = _
  rw [productTransform_prod b (fun i => p i (f i))]
  exact Finset.prod_congr rfl fun i _ => ha i (f i)

/-- A product functional on germs. Its values on germs of products are
independent of all extensions made off the respective ranges. -/
theorem exists_on_germs (h : Local L r d) :
    ∃ D : Germ (Filter.pi L) ℂ →ₗ[ℂ] ℂ, ∀ f : ∀ i, H i,
      D (toGerm (Filter.pi L) (orbitalProduct r f)) = ∏ i, d i (f i) := by
  let p := PiTensorProduct.lift (orbitalProduct r)
  let q := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ V ℂ).compLinearMap d)
  have hk : LinearMap.ker ((toGerm (Filter.pi L)).comp p) ≤ LinearMap.ker q := by
    intro z hz
    have he : (p z : Germ (Filter.pi L) ℂ) = ((0 : (∀ i, X i) → ℂ) : Germ (Filter.pi L) ℂ) :=
      LinearMap.mem_ker.mp hz
    obtain ⟨I, _, S, hS, hsub⟩ := Filter.mem_pi.mp (Germ.coe_eq.mp he)
    obtain ⟨D, hD⟩ := on_rectangle L r d h S hS
    let res : ((∀ i, X i) → ℂ) →ₗ[ℂ] ((∀ i, ↥(S i)) → ℂ) :=
      LinearMap.pi fun x => LinearMap.proj (fun i => (x i).val)
    have hq : q = D.comp (res.comp p) := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      change q (PiTensorProduct.tprod ℂ f) = D (res (p (PiTensorProduct.tprod ℂ f)))
      simp only [q, p, PiTensorProduct.lift.tprod]
      exact (hD f).symm
    have hz' : res (p z) = 0 := by
      funext x
      exact hsub (a := fun i => (x i).val) fun i _ => (x i).property
    rw [LinearMap.mem_ker, hq, LinearMap.comp_apply, LinearMap.comp_apply, hz', map_zero]
  obtain ⟨D, hD⟩ := factor _ _ hk
  refine ⟨D, fun f => ?_⟩
  have he := hD (PiTensorProduct.tprod ℂ f)
  simp only [LinearMap.comp_apply, p, q, PiTensorProduct.lift.tprod] at he
  exact he

/-- One algebraic extension of the product functional to the whole space of germs. -/
def tensor (h : Local L r d) : Germ (Filter.pi L) ℂ →ₗ[ℂ] ℂ :=
  (exists_on_germs L r d h).choose

@[simp] theorem tensor_apply (h : Local L r d) (f : ∀ i, H i) :
    tensor L r d h (toGerm (Filter.pi L) (orbitalProduct r f)) = ∏ i, d i (f i) :=
  (exists_on_germs L r d h).choose_spec f

/-- Uniqueness on the span, without any assertion of uniqueness on general germs. -/
theorem agree (h : Local L r d) {D : Germ (Filter.pi L) ℂ →ₗ[ℂ] ℂ}
    (hD : ∀ f : ∀ i, H i, D (toGerm (Filter.pi L) (orbitalProduct r f)) = ∏ i, d i (f i))
    {g : Germ (Filter.pi L) ℂ}
    (hg : g ∈ Submodule.span ℂ (Set.range (fun f => toGerm (Filter.pi L) (orbitalProduct r f)))) :
    D g = tensor L r d h g := by
  induction hg using Submodule.span_induction with
  | mem _ hm => obtain ⟨f, rfl⟩ := hm; rw [hD, tensor_apply]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, hx]

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

/-- Apply the product construction to local geometric distributions acting
on orbital test classes. -/
theorem geometric (A : V → Tests.{t,v}) (F : ∀ i, Filter (A i).Index)
    (a : ∀ i, H i →ₗ[ℂ] (A i).Q) (b : ∀ i, geometricAt (A i) (F i)) :
    ∃ D : Germ (Filter.pi F) ℂ →ₗ[ℂ] ℂ, ∀ f : ∀ i, H i,
      D (toGerm (Filter.pi F) (fun x => ∏ i, (A i).eval (x i) (a i (f i)))) =
        ∏ i, (b i).val (a i (f i)) := by
  let s := fun i => LinearMap.pi (fun x => ((A i).eval x).comp (a i))
  let e := fun i => (b i).val.comp (a i)
  have he : Local F s e := by
    intro i f hf
    exact (Submodule.mem_dualAnnihilator _).mp (b i).property (a i f) hf
  exact exists_on_germs F s e he

end Langlands.Stabilization.Geometric.GermTensor
