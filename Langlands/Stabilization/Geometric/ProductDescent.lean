import Langlands.Stabilization.Ordinary.UnstableProducts
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Descending multilinear constructions to spaces of product tests -/

noncomputable section
set_option autoImplicit false

open Langlands.Stabilization.Ordinary.TestRestrictions

universe u v w t r

namespace Langlands.Stabilization.Geometric

variable {V : Type u} [Fintype V] {H : V → Type v}
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {T : Type w} [AddCommGroup T] [Module ℂ T]
  {X : V → Type t}

/-- A product map with faithful local function realizations. The global test
can be evaluated on arbitrary tuples of local arguments. -/
structure ProductEvaluation (p : MultilinearMap ℂ H T) (X : V → Type t) where
  atPlace : ∀ i, H i →ₗ[ℂ] (X i → ℂ)
  faithful : ∀ i, Function.Injective (atPlace i)
  evaluate : T →ₗ[ℂ] ((∀ i, X i) → ℂ)
  product : ∀ f x, evaluate (p f) x = ∏ i, atPlace i (f i) (x i)

namespace ProductEvaluation

variable {p : MultilinearMap ℂ H T} (D : ProductEvaluation p X)

open Classical in
private theorem replace_evaluations (ℓ : ∀ i, H i →ₗ[ℂ] ℂ) (s : Finset V) :
    ∃ L : T →ₗ[ℂ] ((∀ i, X i) → ℂ),
      ∀ f x, L (p f) x = ∏ i, if i ∈ s then ℓ i (f i) else D.atPlace i (f i) (x i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨D.evaluate, fun f x => by simpa using D.product f x⟩
  | @insert v s hv ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨r, hr⟩ := (D.atPlace v).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (D.faithful v))
    let slice (x : ∀ i, X i) : T →ₗ[ℂ] (X v → ℂ) :=
      LinearMap.pi fun z => (LinearMap.proj (Function.update x v z)).comp L
    refine ⟨LinearMap.pi fun x => (ℓ v).comp (r.comp (slice x)), ?_⟩
    intro f x
    let a (i : V) := if i ∈ s then ℓ i (f i) else D.atPlace i (f i) (x i)
    let c := ∏ i ∈ Finset.univ.erase v, a i
    have hslice : slice x (p f) = c • D.atPlace v (f v) := by
      funext z
      change L (p f) (Function.update x v z) = c * D.atPlace v (f v) z
      rw [hL, ← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      · simp [hv]
    change ℓ v (r (slice x (p f))) = _
    rw [hslice, map_smul, ← LinearMap.comp_apply, hr, LinearMap.id_apply,
      map_smul, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [a, (Finset.mem_erase.mp hi).1]
    · simp

variable [∀ i, Nonempty (X i)]

include D in
/-- Every pure product of linear functionals is a functional on the test space. -/
theorem exists_product_functional (ℓ : ∀ i, H i →ₗ[ℂ] ℂ) :
    ∃ L : T →ₗ[ℂ] ℂ, ∀ f, L (p f) = ∏ i, ℓ i (f i) := by
  classical
  obtain ⟨L, hL⟩ := D.replace_evaluations ℓ Finset.univ
  let x : ∀ i, X i := fun i => Classical.choice (inferInstance : Nonempty (X i))
  exact ⟨(LinearMap.proj x).comp L, fun f => by simpa using hL f x⟩

include D in
/-- The algebraic tensor product embeds in the global test space. -/
theorem lift_injective : Function.Injective (PiTensorProduct.lift p) := by
  classical
  let b := fun i => Module.Free.chooseBasis ℂ (H i)
  let B := Basis.piTensorProduct b
  intro x y h
  apply B.repr.injective
  ext k
  obtain ⟨L, hL⟩ := D.exists_product_functional (fun i => (b i).coord (k i))
  have hc : B.coord k = L.comp (PiTensorProduct.lift p) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    change B.repr (PiTensorProduct.tprod ℂ f) k = L (PiTensorProduct.lift p
      (PiTensorProduct.tprod ℂ f))
    rw [PiTensorProduct.lift.tprod, hL]
    exact Basis.piTensorProduct_repr_tprod_apply b f k
  change B.coord k x = B.coord k y
  rw [hc, LinearMap.comp_apply, h, LinearMap.comp_apply]

variable {E : Type r} [AddCommGroup E] [Module ℂ E]

/-- Extend a multilinear rule on tuples to a linear map on the global space.
Only the values on the span of products are canonical. -/
def extend (q : MultilinearMap ℂ H E) : T →ₗ[ℂ] E :=
  (PiTensorProduct.lift q).comp ((PiTensorProduct.lift p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.lift_injective)).choose

@[simp] theorem extend_product (q : MultilinearMap ℂ H E) (f : ∀ i, H i) :
    D.extend q (p f) = q f := by
  let h := (PiTensorProduct.lift p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.lift_injective)
  change PiTensorProduct.lift q (h.choose (p f)) = q f
  rw [← PiTensorProduct.lift.tprod (φ := p), ← LinearMap.comp_apply h.choose,
    h.choose_spec, LinearMap.id_apply, PiTensorProduct.lift.tprod]

/-- The linear map on a constrained span determined by a multilinear rule. -/
def descend (P : (∀ i, H i) → Prop) (q : MultilinearMap ℂ H E) :
    products p P →ₗ[ℂ] E :=
  (D.extend q).comp (products p P).subtype

@[simp] theorem descend_product {P : (∀ i, H i) → Prop} (q : MultilinearMap ℂ H E)
    (f : ∀ i, H i) (hf : P f) :
    D.descend P q ⟨p f, product_mem hf⟩ = q f :=
  D.extend_product q f

omit [Fintype V] in
theorem ext_products {P : (∀ i, H i) → Prop}
    {g h : products p P →ₗ[ℂ] E}
    (he : ∀ f (hf : P f), g ⟨p f, product_mem hf⟩ = h ⟨p f, product_mem hf⟩) :
    g = h := by
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨f, hf, rfl⟩ := h; exact he f hf
  | zero => exact (map_zero g).trans (map_zero h).symm
  | add x y hx hy h₁ h₂ =>
    change g (⟨x, hx⟩ + ⟨y, hy⟩) = h (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, h₁, h₂]
  | smul a x hx h₁ =>
    change g (a • (⟨x, hx⟩ : products p P)) = h (a • (⟨x, hx⟩ : products p P))
    rw [map_smul, map_smul, h₁]

end ProductEvaluation

/-- Pointwise product on the full cartesian product of the local domains. -/
def functionProduct (A : ∀ i, Submodule ℂ (X i → ℂ)) :
    MultilinearMap ℂ (fun i => A i) ((∀ i, X i) → ℂ) :=
  MultilinearMap.pi fun x =>
    (MultilinearMap.mkPiAlgebra ℂ V ℂ).compLinearMap
      (fun i => (LinearMap.proj (x i)).comp (A i).subtype)

@[simp] theorem functionProduct_apply (A : ∀ i, Submodule ℂ (X i → ℂ))
    (f : ∀ i, A i) (x : ∀ i, X i) :
    functionProduct A f x = ∏ i, (f i).val (x i) := rfl

/-- The product of local function spaces has the required evaluation maps. -/
def functionEvaluation (A : ∀ i, Submodule ℂ (X i → ℂ)) :
    ProductEvaluation (functionProduct A) X where
  atPlace i := (A i).subtype
  faithful _ := Subtype.val_injective
  evaluate := LinearMap.id
  product := functionProduct_apply A

end Langlands.Stabilization.Geometric
