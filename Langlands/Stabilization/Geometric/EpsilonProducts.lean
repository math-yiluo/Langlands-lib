import Langlands.Stabilization.Geometric.ProductDescent

/-! # Global epsilon maps on product spans -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Stabilization.Ordinary.TestRestrictions

universe u v w t r z

namespace Langlands.Stabilization.Geometric

variable {V : Type u} [Fintype V] {H : V → Type v}
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {Γ : V → Type r} {T : Type w} [AddCommGroup T] [Module ℂ T]
  {X : V → Type t} [∀ i, Nonempty (X i)]
  {p : MultilinearMap ℂ H T} (D : ProductEvaluation p X)

/-- Local orbital evaluations on the full product of argument sets. -/
def orbitalProduct (b : ∀ i, H i →ₗ[ℂ] (Γ i → ℂ)) :
    MultilinearMap ℂ H ((∀ i, Γ i) → ℂ) :=
  MultilinearMap.pi fun γ =>
    (MultilinearMap.mkPiAlgebra ℂ V ℂ).compLinearMap
      (fun i => (LinearMap.proj (γ i)).comp (b i))

@[simp] theorem orbitalProduct_apply (b : ∀ i, H i →ₗ[ℂ] (Γ i → ℂ))
    (f : ∀ i, H i) (γ : ∀ i, Γ i) :
    orbitalProduct b f γ = ∏ i, b i (f i) (γ i) := rfl

theorem orbitalProduct_update (b : ∀ i, H i →ₗ[ℂ] (Γ i → ℂ)) (v : V)
    (a : H v →ₗ[ℂ] (Γ v → ℂ)) (f : ∀ i, H i) (γ : ∀ i, Γ i) :
    orbitalProduct (Function.update b v a) f γ =
      a (f v) (γ v) * ∏ i ∈ Finset.univ.erase v, b i (f i) (γ i) := by
  rw [orbitalProduct_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

variable (s : Finset V) (J : ∀ i, Submodule ℂ (H i))
  (a : ∀ v : s, J v →ₗ[ℂ] (Γ v → ℂ)) (b : ∀ i, H i →ₗ[ℂ] (Γ i → ℂ))

/-- The value prescribed on a product. Omit a summand if the distinguished
factor is outside the local domain. -/
def epsilonFormula (f : ∀ i, H i) (γ : ∀ i, Γ i) : ℂ :=
  ∑ v : s, if h : f v ∈ J v then
    a v ⟨f v, h⟩ (γ v) * ∏ i ∈ Finset.univ.erase v.val, b i (f i) (γ i)
  else 0

/-- Assemble linear extensions, before imposing the global domain. -/
def ProductEvaluation.epsilonExtension : T →ₗ[ℂ] ((∀ i, Γ i) → ℂ) :=
  D.extend (∑ v : s, orbitalProduct (Function.update b v.val (a v).exists_extend.choose))

theorem ProductEvaluation.epsilonExtension_product (f : ∀ i, H i)
    (hf : ∀ v : s, f v ∉ J v → ∃ i, i ≠ v.val ∧ b i (f i) = 0)
    (γ : ∀ i, Γ i) :
    D.epsilonExtension s J a b (p f) γ = epsilonFormula s J a b f γ := by
  rw [epsilonExtension, extend_product, sum_apply, Finset.sum_apply, epsilonFormula]
  apply Finset.sum_congr rfl
  intro v _
  rw [orbitalProduct_update]
  split_ifs with h
  · have he := DFunLike.congr_fun (a v).exists_extend.choose_spec (⟨f v, h⟩ : J v)
    change (a v).exists_extend.choose (f v) = a v ⟨f v, h⟩ at he
    rw [he]
  · obtain ⟨i, hi, hzero⟩ := hf v h
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
      (by rw [hzero]; rfl), mul_zero]

/-- The rule of (3.11) and (3.12′) on the span (3.10). -/
def ProductEvaluation.epsilon :
    globalZero p Set.univ J →ₗ[ℂ] ((∀ i, Γ i) → ℂ) :=
  (D.epsilonExtension s J a b).comp (globalZero p Set.univ J).subtype

theorem ProductEvaluation.epsilon_product (f : ∀ i, H i) (hf : ∀ i, f i ∈ J i)
    (γ : ∀ i, Γ i) :
    D.epsilon s J a b ⟨p f, product_mem (fun i _ => hf i)⟩ γ =
      ∑ v : s, a v ⟨f v, hf v⟩ (γ v) *
        ∏ i ∈ Finset.univ.erase v.val, b i (f i) (γ i) := by
  change D.epsilonExtension s J a b (p f) γ = _
  rw [epsilonExtension_product _ _ _ _ _ _ (fun v h => (h (hf v)).elim)]
  simp only [epsilonFormula, dite_eq_left (hf _)]

theorem ProductEvaluation.epsilon_unique
    (g : globalZero p Set.univ J →ₗ[ℂ] ((∀ i, Γ i) → ℂ))
    (hg : ∀ f (hf : ∀ i, f i ∈ J i) γ,
      g ⟨p f, product_mem (fun i _ => hf i)⟩ γ =
        ∑ v : s, a v ⟨f v, hf v⟩ (γ v) *
          ∏ i ∈ Finset.univ.erase v.val, b i (f i) (γ i)) :
    g = D.epsilon s J a b := by
  apply ext_products
  intro f hf
  funext γ
  have h : ∀ i, f i ∈ J i := fun i => hf i trivial
  exact (hg f h γ).trans (D.epsilon_product s J a b f h γ).symm

variable {S : V → Type z} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
  (σ : ∀ i, H i →ₗ[ℂ] S i)

/-- Transfer on the product span is determined by the local transfers. -/
def ProductEvaluation.tensorTransfer : T →ₗ[ℂ] PiTensorProduct ℂ S :=
  D.extend ((PiTensorProduct.tprod ℂ).compLinearMap σ)

theorem ProductEvaluation.tensorTransfer_product (f : ∀ i, H i) :
    D.tensorTransfer σ (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)) :=
  D.extend_product _ f

variable (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
  (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
  (c : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ] (Γ v → ℂ))

/-- The domain of (3.12) is the intersection with the global unstable space. -/
def ProductEvaluation.unstableEpsilon :
    (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ]
      ((∀ i, Γ i) → ℂ) :=
  (D.epsilonExtension s (fun i => J i ⊓ LinearMap.ker (σ i)) c b).comp
    (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T).subtype

include hq in
theorem unstableProduct_mem (f : ∀ i, H i) (hf : ∀ i, f i ∈ J i) (hu : HasUnstable σ f) :
    p f ∈ globalZero p Set.univ J ⊓ LinearMap.ker q := by
  rw [globalZero_inf_ker p σ q hq]
  exact product_mem ⟨fun i _ => hf i, hu⟩

include hq in
theorem ProductEvaluation.unstableEpsilon_product
    (hb : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (f : ∀ i, H i) (hf : ∀ i, f i ∈ J i) (hu : HasUnstable σ f) (γ : ∀ i, Γ i) :
    D.unstableEpsilon s J b σ q c ⟨p f, unstableProduct_mem J σ q hq f hf hu⟩ γ =
      epsilonFormula s (fun i => J i ⊓ LinearMap.ker (σ i)) c b f γ := by
  refine D.epsilonExtension_product s (fun i => J i ⊓ LinearMap.ker (σ i)) c b f ?_ γ
  intro v h
  obtain ⟨i, hi⟩ := hu
  refine ⟨i, ?_, hb i (show f i ∈ LinearMap.ker (σ i) from hi)⟩
  rintro rfl
  exact h ⟨hf _, hi⟩

include hq in
theorem unstable_ext {E : Type*} [AddCommGroup E] [Module ℂ E]
    {g h : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ] E}
    (he : ∀ f (hf : ∀ i, f i ∈ J i) (hu : HasUnstable σ f),
      g ⟨p f, unstableProduct_mem J σ q hq f hf hu⟩ =
      h ⟨p f, unstableProduct_mem J σ q hq f hf hu⟩) : g = h := by
  have hs := globalZero_inf_ker p σ q hq Set.univ J
  let L := Submodule.inclusion (le_of_eq hs.symm)
  have e : g.comp L = h.comp L := by
    apply ProductEvaluation.ext_products
    intro f hf
    exact he f (fun i => hf.1 i trivial) hf.2
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  exact DFunLike.congr_fun e ⟨x, le_of_eq hs hx⟩

include hq in
theorem ProductEvaluation.unstableEpsilon_unique
    (hb : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (g : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ]
      ((∀ i, Γ i) → ℂ))
    (hg : ∀ f (hf : ∀ i, f i ∈ J i) (hu : HasUnstable σ f) γ,
      g ⟨p f, unstableProduct_mem J σ q hq f hf hu⟩ γ =
        epsilonFormula s (fun i => J i ⊓ LinearMap.ker (σ i)) c b f γ) :
    g = D.unstableEpsilon s J b σ q c := by
  apply unstable_ext J σ q hq
  intro f hf hu
  funext γ
  exact (hg f hf hu γ).trans (D.unstableEpsilon_product s J b σ q hq c hb f hf hu γ).symm

variable (A : ∀ v : s, Submodule ℂ (Γ v → ℂ)) (B : ∀ i, Submodule ℂ (Γ i → ℂ))

/-- Products with a prescribed class of functions at one distinguished place
and an ordinary class elsewhere, closed under linear combinations. -/
def singlePlaceSpan : Submodule ℂ ((∀ i, Γ i) → ℂ) :=
  Submodule.span ℂ {g | ∃ (v : s) (u : A v) (w : ∀ i, B i),
    g = fun γ => u.val (γ v) * ∏ i ∈ Finset.univ.erase v.val, (w i).val (γ i)}

theorem epsilonFormula_mem
    (ha : ∀ v x, a v x ∈ A v) (hb : ∀ i x, b i x ∈ B i) (f : ∀ i, H i) :
    epsilonFormula s J a b f ∈ singlePlaceSpan s A B := by
  let w : ∀ i, B i := fun i => ⟨b i (f i), hb i _⟩
  let term (v : s) : (∀ i, Γ i) → ℂ :=
    if h : f v ∈ J v then
      fun γ => a v ⟨f v, h⟩ (γ v) * ∏ i ∈ Finset.univ.erase v.val, b i (f i) (γ i)
    else 0
  have he : epsilonFormula s J a b f = ∑ v : s, term v := by
    funext γ
    rw [epsilonFormula, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro v _
    unfold term
    split_ifs <;> rfl
  rw [he]
  apply Submodule.sum_mem
  intro v _
  unfold term
  split_ifs with h
  · exact Submodule.subset_span ⟨v, ⟨a v ⟨f v, h⟩, ha v _⟩, w, rfl⟩
  · exact Submodule.zero_mem _

theorem ProductEvaluation.epsilon_mem
    (ha : ∀ v x, a v x ∈ A v) (hb : ∀ i x, b i x ∈ B i)
    (x : globalZero p Set.univ J) :
    D.epsilon s J a b x ∈ singlePlaceSpan s A B := by
  have h : globalZero p Set.univ J ≤
      (singlePlaceSpan s A B).comap (D.epsilonExtension s J a b) := by
    apply products_le.mpr
    intro f hf
    rw [Submodule.mem_comap, funext (D.epsilonExtension_product s J a b f
      (fun v hn => (hn (hf v trivial)).elim))]
    exact epsilonFormula_mem s J a b A B ha hb f
  exact h x.property

include hq in
theorem ProductEvaluation.unstableEpsilon_mem
    (hker : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (hc : ∀ v x, c v x ∈ A v) (hb : ∀ i x, b i x ∈ B i)
    (x : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T)) :
    D.unstableEpsilon s J b σ q c x ∈ singlePlaceSpan s A B := by
  let K : ∀ i, Submodule ℂ (H i) := fun i => J i ⊓ LinearMap.ker (σ i)
  have h : globalZero p Set.univ J ⊓ LinearMap.ker q ≤
      (singlePlaceSpan s A B).comap (D.epsilonExtension s K c b) := by
    rw [globalZero_inf_ker p σ q hq]
    apply products_le.mpr
    rintro f ⟨hf, hu⟩
    have he : D.epsilonExtension s K c b (p f) = epsilonFormula s K c b f :=
      funext (D.unstableEpsilon_product s J b σ q hq c hker f (fun i => hf i trivial) hu)
    rw [Submodule.mem_comap, he]
    exact epsilonFormula_mem s K c b A B hc hb f
  exact h x.property

end Langlands.Stabilization.Geometric
