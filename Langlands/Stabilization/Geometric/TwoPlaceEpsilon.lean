import Langlands.Stabilization.Geometric.EpsilonProducts

/-! # Simultaneous test restrictions and two-place cuspidality of epsilon products -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Stabilization.Ordinary.TestRestrictions

universe u v w t r k

namespace Langlands.Stabilization.Geometric

private theorem projection_preserving {H : Type*} [AddCommGroup H] [Module ℂ H]
    (C J : Submodule ℂ H) :
    ∃ e : Module.End ℂ H, (∀ x, e x ∈ J) ∧ (∀ x ∈ J, e x = x) ∧ ∀ x ∈ C, e x ∈ C := by
  obtain ⟨r, hr, hc⟩ := split_preserving J.mkQ C
  refine ⟨LinearMap.id - r.comp J.mkQ, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · change x - r (J.mkQ x) ∈ J
    rw [← Submodule.Quotient.mk_eq_zero]
    change J.mkQ (x - r (J.mkQ x)) = 0
    rw [map_sub, hr, sub_self]
  · change x - r (J.mkQ x) = x
    have h : J.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hx
    rw [h, map_zero, sub_zero]
  · exact C.sub_mem hx (hc x hx)

variable {V : Type u} [Fintype V] {H : V → Type v}
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {T : Type w} [AddCommGroup T] [Module ℂ T] {U : V → Type t} [∀ i, Nonempty (U i)]
  {p : MultilinearMap ℂ H T} (D : ProductEvaluation p U)
  (C J : ∀ i, Submodule ℂ (H i))

include D in
/-- The intersection on p. 40 can be computed inside the local zero spaces. -/
theorem ProductEvaluation.twoPlaceZero_restrict :
    twoPlaceZero p C Set.univ J = twoPlace (p.compLinearMap (fun i => (J i).subtype))
      (fun i => (C i).comap (J i).subtype) := by
  choose e he hfix hc using fun i => projection_preserving (C i) (J i)
  let d := D.extend (p.compLinearMap e)
  have hd (f : ∀ i, H i) : d (p f) = p (fun i => e i (f i)) := D.extend_product _ f
  have hfix' : d.comp (globalZero p Set.univ J).subtype = (globalZero p Set.univ J).subtype := by
    apply ProductEvaluation.ext_products
    intro f hf
    change d (p f) = p f
    rw [hd]
    exact congrArg p (funext fun i => hfix i _ (hf i trivial))
  have hmap : twoPlace p C ≤ (twoPlace (p.compLinearMap (fun i => (J i).subtype))
      (fun i => (C i).comap (J i).subtype)).comap d := by
    apply products_le.mpr
    rintro f ⟨i, j, hij, hi, hj⟩
    rw [Submodule.mem_comap, hd]
    exact product_mem (p := p.compLinearMap (fun i => (J i).subtype))
      (f := fun k => ⟨e k (f k), he k _⟩)
      ⟨i, j, hij, hc i _ hi, hc j _ hj⟩
  apply le_antisymm
  · rintro x ⟨hx, hz⟩
    have heq : d x = x := DFunLike.congr_fun hfix' ⟨x, hz⟩
    exact heq ▸ Submodule.mem_comap.mp (hmap hx)
  · apply products_le.mpr
    rintro f ⟨i, j, hij, hi, hj⟩
    change p (fun i => (f i).val) ∈ _
    exact ⟨product_mem ⟨i, j, hij, hi, hj⟩, product_mem (fun i _ => (f i).property)⟩

include D in
theorem ProductEvaluation.twoPlaceZero_eq :
    twoPlaceZero p C Set.univ J = products p (fun f => AtTwo C f ∧ ∀ i, f i ∈ J i) := by
  rw [D.twoPlaceZero_restrict C J]
  apply le_antisymm
  · apply products_le.mpr
    intro f hf
    exact product_mem (f := fun i => (f i).val) ⟨hf, fun i => (f i).property⟩
  · apply products_le.mpr
    rintro f ⟨hf, h⟩
    exact product_mem (p := p.compLinearMap (fun i => (J i).subtype))
      (f := fun i => ⟨f i, h i⟩) hf

variable {S : V → Type k} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
  (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
  (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))

include D hq in
/-- First restrict the local spaces, then split the transfer there. -/
theorem ProductEvaluation.twoPlaceZero_inf_ker :
    twoPlaceZero p C Set.univ J ⊓ LinearMap.ker q =
      products p (fun f => AtTwo C f ∧ (∀ i, f i ∈ J i) ∧ HasUnstable σ f) := by
  rw [D.twoPlaceZero_restrict C J, twoPlace_inf_ker _ (fun i => (σ i).domRestrict (J i)) q
    (fun f => hq (fun i => (f i).val))]
  apply le_antisymm
  · apply products_le.mpr
    rintro f ⟨hf, hu⟩
    exact product_mem (f := fun i => (f i).val) ⟨hf, fun i => (f i).property, hu⟩
  · apply products_le.mpr
    rintro f ⟨hf, h, hu⟩
    exact product_mem (p := p.compLinearMap (fun i => (J i).subtype))
      (f := fun i => ⟨f i, h i⟩) ⟨hf, hu⟩

variable {Γ : V → Type r} (F : ∀ i, Submodule ℂ (Γ i → ℂ))

/-- Span on the orbital side with the prescribed vanishing at two distinct places. -/
def twoPlaceValues : Submodule ℂ ((∀ i, Γ i) → ℂ) :=
  twoPlace (orbitalProduct (fun i : V => (LinearMap.id : Module.End ℂ (Γ i → ℂ)))) F

variable (s : Finset V) (a : ∀ v : s, J v →ₗ[ℂ] (Γ v → ℂ))
  (b : ∀ i, H i →ₗ[ℂ] (Γ i → ℂ)) (hb : ∀ i x, x ∈ C i → b i x ∈ F i)

include hb in
theorem epsilonFormula_twoPlace
    (ha : ∀ (v : s) (x : J v), x.val ∈ C v → a v x ∈ F v)
    (f : ∀ i, H i) (hf : AtTwo C f) : epsilonFormula s J a b f ∈ twoPlaceValues F := by
  let g (v : s) := Function.update (fun i => b i (f i)) v.val
    (if h : f v ∈ J v then a v ⟨f v, h⟩ else 0)
  have e : epsilonFormula s J a b f = ∑ v : s, fun γ : ∀ i, Γ i => ∏ i, g v i (γ i) := by
    funext γ
    rw [epsilonFormula, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v.val)]
    have hprod : (∏ i ∈ Finset.univ.erase v.val, g v i (γ i)) =
        ∏ i ∈ Finset.univ.erase v.val, b i (f i) (γ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      unfold g
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hprod]
    unfold g
    rw [Function.update_self]
    split_ifs <;> simp
  rw [e]
  apply Submodule.sum_mem
  intro v _
  have h (i : V) (hi : f i ∈ C i) : g v i ∈ F i := by
    unfold g
    by_cases e : i = v.val
    · subst i
      rw [Function.update_self]
      split_ifs with hv
      · exact ha v _ hi
      · exact zero_mem _
    · rw [Function.update_of_ne e]
      exact hb i _ hi
  obtain ⟨i, j, hij, hi, hj⟩ := hf
  exact product_mem (f := g v) ⟨i, j, hij, h i hi, h j hj⟩

include hb in
theorem ProductEvaluation.epsilon_twoPlace
    (ha : ∀ (v : s) (x : J v), x.val ∈ C v → a v x ∈ F v)
    (x : globalZero p Set.univ J) (hx : x.val ∈ twoPlace p C) :
    D.epsilon s J a b x ∈ twoPlaceValues F := by
  have h : twoPlaceZero p C Set.univ J ≤ (twoPlaceValues F).comap (D.epsilonExtension s J a b) := by
    rw [D.twoPlaceZero_eq C J]
    apply products_le.mpr
    rintro f ⟨hf, hj⟩
    rw [Submodule.mem_comap, funext (D.epsilonExtension_product s J a b f
      (fun v hn => (hn (hj v)).elim))]
    exact epsilonFormula_twoPlace C J F s a b hb ha f hf
  exact h ⟨hx, x.property⟩

include hb hq in
theorem ProductEvaluation.unstableEpsilon_twoPlace
    (c : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ] (Γ v → ℂ))
    (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (hc : ∀ (v : s) (x : ↥(J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v))),
      x.val ∈ C v → c v x ∈ F v)
    (x : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T))
    (hx : x.val ∈ twoPlace p C) : D.unstableEpsilon s J b σ q c x ∈ twoPlaceValues F := by
  let K := fun i => J i ⊓ LinearMap.ker (σ i)
  have h : twoPlaceZero p C Set.univ J ⊓ LinearMap.ker q ≤
      (twoPlaceValues F).comap (D.epsilonExtension s K c b) := by
    rw [D.twoPlaceZero_inf_ker C J σ q hq]
    apply products_le.mpr
    rintro f ⟨hf, hj, hu⟩
    have e : D.epsilonExtension s K c b (p f) = epsilonFormula s K c b f :=
      funext (D.unstableEpsilon_product s J b σ q hq c hk f hj hu)
    rw [Submodule.mem_comap, e]
    exact epsilonFormula_twoPlace C K F s c b hb hc f hf
  exact h ⟨⟨hx, x.property.1⟩, x.property.2⟩

end Langlands.Stabilization.Geometric
