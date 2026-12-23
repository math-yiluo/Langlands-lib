import Langlands.Stabilization.Geometric.CuspidalTrace
import Langlands.Stabilization.Geometric.ParabolicEpsilon

/-! # Two-place representatives of epsilon values in the trace test space -/

noncomputable section
set_option autoImplicit false
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

namespace Langlands.Stabilization.Geometric.EpsilonData

variable {ι : Type*} {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {s : Finset ι} {J : ∀ i, Submodule ℂ (H i)} {A : Type*} (E : EpsilonData s J A)
    (C : ∀ i, Submodule ℂ (H i)) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (P : ↥s → TraceProducts ι U) (ℓ : A → U →ₗ[ℂ] ℂ)

/-- Local realization of ordinary and distinguished values, preserving
cuspidality when present. No simultaneous choice of linear lifts is required. -/
structure LocalLifts [Fintype ι] where
  orbital : ∀ (v : s) i, (P v).H i →ₗ[ℂ] (E.Γ i → ℂ)
  product : ∀ v g x, ℓ x ((P v).prod g) = ∏ i, orbital v i (g i) (E.loc x i)
  ordinary : ∀ (v : s) i, i ≠ v.val → ∀ x : H i,
    ∃ y, orbital v i y = E.b i x ∧ (x ∈ C i → y ∈ (P v).cusp i)
  weighted : ∀ (v : s) (x : J v),
    ∃ y, orbital v v y = E.a v x ∧ (x.val ∈ C v → y ∈ (P v).cusp v)

variable [Fintype ι] {T : Type*} [AddCommGroup T] [Module ℂ T]
    {p : MultilinearMap ℂ H T} {X : ι → Type*} [∀ i, Nonempty (X i)]
    (D : ProductEvaluation p X)

/-- Restrict the global transform to the arguments of the trace expansion. -/
def localized : T →ₗ[ℂ] (A → ℂ) :=
  LinearMap.pi fun x => (LinearMap.proj (E.loc x)).comp (E.transform D)

variable {E C P ℓ} (L : E.LocalLifts C P ℓ)

include L in
theorem LocalLifts.product_mem_image (f : ∀ i, H i) (hf : AtTwo C f) (ha : E.Allowed f) :
    E.localized D (p f) ∈ (TraceProducts.cuspidal P).map (LinearMap.pi ℓ) := by
  let term (v : s) (x : A) :=
    if h : f v ∈ J v then E.a v ⟨f v, h⟩ (E.loc x v) *
      ∏ i ∈ Finset.univ.erase v.val, E.b i (f i) (E.loc x i) else 0
  have he : E.localized D (p f) = ∑ v : s, term v := by
    funext x
    rw [Finset.sum_apply]
    exact D.epsilonExtension_product s J E.a E.b f ha (E.loc x)
  rw [he]
  apply Submodule.sum_mem
  intro v _
  by_cases hv : f v ∈ J v
  · let b := Function.update (fun i => E.b i (f i)) v.val (E.a v ⟨f v, hv⟩)
    have hlocal : ∀ i, ∃ y, L.orbital v i y = b i ∧ (f i ∈ C i → y ∈ (P v).cusp i) := by
      intro i
      by_cases e : i = v.val
      · subst i
        unfold b
        rw [Function.update_self]
        exact L.weighted v ⟨f v, hv⟩
      · unfold b
        rw [Function.update_of_ne e]
        exact L.ordinary v i e (f i)
    choose g hg hc using hlocal
    have hg' : AtTwo (P v).cusp g := by
      obtain ⟨i, j, hij, hi, hj⟩ := hf
      exact ⟨i, j, hij, hc i hi, hc j hj⟩
    refine Submodule.mem_map.mpr ⟨(P v).prod g, ?_, ?_⟩
    · exact (le_iSup (fun w => twoPlace (P w).prod (P w).cusp) v) (product_mem hg')
    funext x
    change ℓ x ((P v).prod g) = term v x
    unfold term
    rw [L.product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v.val), hg, dite_eq_left hv]
    unfold b
    rw [Function.update_self]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
    rw [hg]
    unfold b
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · have hz : term v = 0 := by
      funext x
      exact dite_eq_right hv
    rw [hz]
    exact zero_mem _

include L in
/-- Lift the whole span by taking a linear image of the cuspidal submodule. -/
theorem LocalLifts.represent {R : (∀ i, H i) → Prop}
    (hr : ∀ f, R f → AtTwo C f ∧ E.Allowed f) (t : T) (ht : t ∈ products p R) :
    ∃ g ∈ TraceProducts.cuspidal P, ∀ x, ℓ x g = E.transform D t (E.loc x) := by
  have h : products p R ≤ ((TraceProducts.cuspidal P).map (LinearMap.pi ℓ)).comap
      (E.localized D) := by
    apply products_le.mpr
    intro f hf
    exact L.product_mem_image D f (hr f hf).1 (hr f hf).2
  obtain ⟨g, hg, he⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp (h ht))
  exact ⟨g, hg, congrFun he⟩

include L in
theorem LocalLifts.invariant (t : T) (ht : t ∈ twoPlaceZero p C Set.univ J) :
    ∃ g ∈ TraceProducts.cuspidal P, ∀ x, ℓ x g = E.transform D t (E.loc x) := by
  rw [D.twoPlaceZero_eq C J] at ht
  exact L.represent D (fun _ h => ⟨h.1, E.allowed_of_mem h.2⟩) t ht

variable {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))

include hq in
theorem LocalLifts.stable {principal : Prop} {E : EpsilonData s (stableDomain σ J principal) A}
    (L : E.LocalLifts C P ℓ)
    (hb : principal → ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (E.b i))
    (t : T) (ht : t ∈ twoPlaceZero p C Set.univ J ⊓ LinearMap.ker q) :
    ∃ g ∈ TraceProducts.cuspidal P, ∀ x, ℓ x g = E.transform D t (E.loc x) := by
  rw [D.twoPlaceZero_inf_ker C J σ q hq] at ht
  exact L.represent D (fun _ h => ⟨h.1, E.allowed_stable σ hb h.2.1 h.2.2⟩) t ht

end Langlands.Stabilization.Geometric.EpsilonData
