import Langlands.Stabilization.Geometric.UnramifiedProductBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Recovering ordinary product indices by interpolation on tensor tests -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    {p : A.ζ.Part A.V} {q : A.ζ.Part S}

/-- Partial evaluations on one part. The finite set of orbital integrals
at the new places may vary with the distribution. -/
structure TensorPart (Y : A.Enlargement S) (p : A.ζ.Part A.V) (q : A.ζ.Part S) : Prop where
  separates : ∀ d e : Y.D.U q, (∀ f g, d.val (Y.P.tensor f g) = e.val (Y.P.tensor f g)) → d = e
  original : ∀ (d : Y.D.U q) (g : Y.P.tests), d.val.comp (Y.P.tensor.flip g) ∈ A.D.U p
  added : ∀ d : Y.D.U q, ∃ K : Finset (A.Z.unramifiedClasses A.V S),
    (∀ i : A.D.gamma p, ∀ k ∈ K, (Y.I.product ⟨p,i⟩ k).1 = q) ∧
    ∀ f, d.val.comp (Y.P.tensor f) ∈ Submodule.span ℂ (Y.P.orbital '' (K : Set _))

variable {Y : A.Enlargement S}

namespace TensorPart

private theorem interpolate (hi : LinearIndependent ℂ Y.P.orbital)
    (K : Finset (A.Z.unramifiedClasses A.V S)) (k : A.Z.unramifiedClasses A.V S) :
    ∃ g : Y.P.tests, ∀ t ∈ K, Y.P.orbital t g = if t = k then 1 else 0 := by
  let W := Submodule.span ℂ (Y.P.orbital '' ((K : Set _) \ {k}))
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ (K.finite_toSet.sdiff.image _)
  have hn : Y.P.orbital k ∉ W := hi.notMem_span_image (by simp)
  have hd : Y.P.orbital k ∉ W.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [Submodule.mem_dualAnnihilator] at hd
  push Not at hd
  obtain ⟨g,hg,he⟩ := hd
  refine ⟨(Y.P.orbital k g)⁻¹ • g,fun t ht => ?_⟩
  rw [map_smul,smul_eq_mul]
  split
  · subst t
    exact inv_mul_cancel₀ he
  · rename_i h
    have hz := (Submodule.mem_dualCoannihilator g).mp hg (Y.P.orbital t)
      (Submodule.subset_span ⟨t,⟨ht,h⟩,rfl⟩)
    rw [hz,mul_zero]

private theorem interpolate_sum (K : Finset (A.Z.unramifiedClasses A.V S))
    (b : A.Z.unramifiedClasses A.V S → Y.P.tests)
    (hb : ∀ k, ∀ t ∈ K, Y.P.orbital t (b k) = if t = k then 1 else 0)
    (l : Y.P.tests →ₗ[ℂ] ℂ) (hl : l ∈ Submodule.span ℂ (Y.P.orbital '' (K : Set _)))
    (g : Y.P.tests) : l g = ∑ k ∈ K, l (b k) * Y.P.orbital k g := by
  induction hl using Submodule.span_induction with
  | mem a h =>
    obtain ⟨t,ht,rfl⟩ := h
    simp only [hb _ t ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      ite_eq_left (show t ∈ K from ht)]
  | zero => simp
  | add a b ha hb ea eb => simp only [LinearMap.add_apply, add_mul, Finset.sum_add_distrib, ← ea, ← eb]
  | smul z a ha e => simp only [LinearMap.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← e]

private theorem product_value (a : A.D.Γ) (k : A.Z.unramifiedClasses A.V S)
    (f : A.T.space) (g : Y.P.tests) :
    Y.D.invariant (Y.I.product a k) (Y.P.tensor f g) = A.D.invariant a f * Y.P.orbital k g := by
  have e := Y.P.pair_apply a k f g
  rw [Y.I.pair_eq,Finsupp.sum_single_index (by simp),one_mul] at e
  exact e

/-- Take a product in the ordinary basis by linearity on its original factor. -/
def productMap (Y : A.Enlargement S) (p : A.ζ.Part A.V)
    (k : A.Z.unramifiedClasses A.V S) : A.D.U p →ₗ[ℂ] (Y.T.space →ₗ[ℂ] ℂ) :=
  (A.D.A p).constr ℂ fun i => Y.D.invariant (Y.I.product ⟨p,i⟩ k)

theorem productMap_apply (k : A.Z.unramifiedClasses A.V S) (i : A.D.gamma p) :
    productMap Y p k (A.D.A p i) = Y.D.invariant (Y.I.product ⟨p,i⟩ k) :=
  Module.Basis.constr_basis _ _ _ _

theorem productMap_tensor (k : A.Z.unramifiedClasses A.V S) (a : A.D.U p)
    (f : A.T.space) (g : Y.P.tests) :
    productMap Y p k a (Y.P.tensor f g) = a.val f * Y.P.orbital k g := by
  have ha : a ∈ Submodule.span ℂ (Set.range (A.D.A p)) := by rw [Module.Basis.span_eq]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [productMap_apply,product_value]
    rfl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,LinearMap.add_apply,Submodule.coe_add,hx,hy,add_mul]
  | smul z x _ hx => simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul,hx,smul_eq_mul,mul_assoc]

private theorem productMap_mem (k : A.Z.unramifiedClasses A.V S)
    (hk : ∀ i : A.D.gamma p, (Y.I.product ⟨p,i⟩ k).1 = q) (a : A.D.U p)
    (W : Submodule ℂ (Y.T.space →ₗ[ℂ] ℂ))
    (hw : ∀ i : A.D.gamma p, Y.D.invariant (Y.I.product ⟨p,i⟩ k) ∈ W) :
    productMap Y p k a ∈ Y.D.U q ⊓ W := by
  have ha : a ∈ Submodule.span ℂ (Set.range (A.D.A p)) := by rw [Module.Basis.span_eq]; trivial
  suffices hl : Submodule.span ℂ (Set.range (A.D.A p)) ≤
      (Y.D.U q ⊓ W).comap (productMap Y p k) from hl ha
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,productMap_apply]
  exact ⟨(hk i) ▸ (Y.D.A _ (Y.I.product ⟨p,i⟩ k).2).property,hw i⟩

theorem products (D : Y.TensorPart p q) (hi : LinearIndependent ℂ Y.P.orbital)
    (j : Y.D.gamma q) : ∃ (i : A.D.gamma p) (k : A.Z.unramifiedClasses A.V S),
      Y.I.product ⟨p,i⟩ k = ⟨q,j⟩ := by
  by_contra! hn
  let d := Y.D.A q j
  let L := Y.atLevel.coordinate q ⟨q,j⟩
  obtain ⟨K,hK,hs⟩ := D.added d
  choose b hb using interpolate hi K
  let a (k) : A.D.U p := ⟨d.val.comp (Y.P.tensor.flip (b k)),D.original d (b k)⟩
  let t := ∑ k ∈ K, productMap Y p k (a k)
  have ht : t ∈ Y.D.U q ⊓ LinearMap.ker L := by
    refine Submodule.sum_mem _ fun k hk => productMap_mem k (fun i => hK i k hk) _ _ ?_
    intro i
    rw [LinearMap.mem_ker]
    have he := hK i k hk
    have ne := hn i k
    generalize Y.I.product ⟨p,i⟩ k = z at he ne ⊢
    obtain ⟨p',i'⟩ := z
    change p' = q at he
    subst p'
    exact (Y.atLevel.coordinate_invariant q ⟨q,j⟩ i').trans (ite_eq_right ne)
  have he : d = ⟨t,ht.1⟩ := by
    refine D.separates _ _ fun f g => ?_
    change d.val (Y.P.tensor f g) = t (Y.P.tensor f g)
    simp only [t,LinearMap.sum_apply,productMap_tensor]
    exact interpolate_sum K b hb _ (hs f) g
  have hz : L d.val = 0 := by rw [he]; exact ht.2
  have hu : L d.val = 1 :=
    (Y.atLevel.coordinate_invariant q ⟨q,j⟩ j).trans (ite_eq_left rfl)
  exact one_ne_zero (hu.symm.trans hz)

end TensorPart

theorem ordinaryProducts_of_tensorParts (hi : LinearIndependent ℂ Y.P.orbital)
    (h : ∀ δ l, Y.TensorPart δ.1 (Y.I.productE δ l).1) : Y.OrdinaryProducts :=
  fun δ l j => (h δ l).products hi j

end Langlands.Stabilization.Geometric.CoefficientCase.Enlargement
