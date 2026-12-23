import Langlands.Stabilization.Geometric.DescentRestriction
import Langlands.Stabilization.Geometric.TwoPlaceEpsilon

/-! # Coefficient sums of epsilon values on products -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Stabilization.Ordinary.TestRestrictions

namespace Langlands.Stabilization.Geometric

variable {V : Type*} [Fintype V] {H : V → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {Γ : V → Type*} {T : Type*} [AddCommGroup T] [Module ℂ T]
  {X : V → Type*} [∀ i, Nonempty (X i)] {A : Type*}
  {p : MultilinearMap ℂ H T} (P : ProductEvaluation p X)
  (s : Finset V) (J : ∀ i, Submodule ℂ (H i))
  (a : ∀ v : s, J v →ₗ[ℂ] (Γ v → ℂ)) (b : ∀ i, H i →ₗ[ℂ] (Γ i → ℂ))
  (loc : A → ∀ i, Γ i) (f : ∀ i, H i) (D : A → PlaceFactors V)

/-- Identify the local factors at every localization of a basis element.
The weighted identity is required only on its local domain. -/
def LocalValues : Prop :=
  (∀ x i, (D x).ordinary i = b i (f i) (loc x i)) ∧
    ∀ x (v : s) (h : f v ∈ J v), (D x).weighted v = a v ⟨f v, h⟩ (loc x v)

variable {s J a b loc f D}

/-- The complement product also annihilates the actual weighted value at an
index where the epsilon map is undefined. -/
theorem LocalValues.sum (h : LocalValues s J a b loc f D)
    (hz : ∀ v : s, f v ∉ J v → ∃ i, i ≠ v.val ∧ b i (f i) = 0) (x : A) :
    ∑ i ∈ s, (D x).term i = epsilonFormula s J a b f (loc x) := by
  rw [← Finset.sum_attach s (fun i => (D x).term i)]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : f v ∈ J v
  · rw [dite_eq_left hv, PlaceFactors.term, h.2 x v hv]
    simp only [h.1]
  rw [dite_eq_right hv]
  obtain ⟨i, hi, he⟩ := hz v hv
  exact (D x).term_zero_of_other hi (by rw [h.1, he]; rfl)

variable (c : A → ℂ)

/-- Coefficient expansion on an orbital function, evaluated at the localized
arguments of the global basis. -/
def coefficientValue (loc : A → ∀ i, Γ i) (g : (∀ i, Γ i) → ℂ) : ℂ :=
  ∑ᶠ x, c x * g (loc x)

include P in
theorem LocalValues.contribution (h : LocalValues s J a b loc f D)
    (hz : ∀ v : s, f v ∉ J v → ∃ i, i ≠ v.val ∧ b i (f i) = 0)
    (hd : PlaceFactors.Finite c D) :
    PlaceFactors.contribution c D s = coefficientValue c loc (P.epsilonExtension s J a b (p f)) := by
  rw [← PlaceFactors.sum_contribution c D hd]
  refine finsum_congr fun x => congrArg (c x * ·) ?_
  rw [P.epsilonExtension_product s J a b f hz, h.sum hz]

include P in
theorem LocalValues.support (h : LocalValues s J a b loc f D)
    (hz : ∀ v : s, f v ∉ J v → ∃ i, i ≠ v.val ∧ b i (f i) = 0)
    (hd : PlaceFactors.Finite c D) :
    (Function.support fun x => c x * P.epsilonExtension s J a b (p f) (loc x)).Finite := by
  refine (s.finite_toSet.biUnion (fun i _ => hd i)).subset ?_
  intro x hx
  change c x * P.epsilonExtension s J a b (p f) (loc x) ≠ 0 at hx
  rw [P.epsilonExtension_product s J a b f hz, ← h.sum hz, Finset.mul_sum] at hx
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact Set.mem_biUnion hi hn

include P in
theorem LocalValues.epsilon (h : LocalValues s J a b loc f D) (hf : ∀ i, f i ∈ J i)
    (hd : PlaceFactors.Finite c D) :
    PlaceFactors.contribution c D s =
      coefficientValue c loc (P.epsilon s J a b ⟨p f, product_mem (fun i _ => hf i)⟩) :=
  h.contribution P c (fun v hn => (hn (hf v)).elim) hd

variable {S : V → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
  (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
  (hq : ∀ g, q (p g) = PiTensorProduct.tprod ℂ (fun i => σ i (g i)))
  (a' : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ] (Γ v → ℂ))

omit [Fintype V] in
theorem missing_unstable_factor (hb : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (hf : ∀ i, f i ∈ J i) (hu : HasUnstable σ f) (v : V)
    (hn : f v ∉ J v ⊓ LinearMap.ker (σ v)) : ∃ i, i ≠ v ∧ b i (f i) = 0 := by
  obtain ⟨i, hi⟩ := hu
  refine ⟨i, ?_, hb i (show f i ∈ LinearMap.ker (σ i) from hi)⟩
  rintro rfl
  exact hn ⟨hf _, hi⟩

include P hq in
theorem LocalValues.unstableEpsilon
    (h : LocalValues s (fun i => J i ⊓ LinearMap.ker (σ i)) a' b loc f D)
    (hb : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (hf : ∀ i, f i ∈ J i) (hu : HasUnstable σ f) (hd : PlaceFactors.Finite c D) :
    PlaceFactors.contribution c D s = coefficientValue c loc
      (P.unstableEpsilon s J b σ q a' ⟨p f, unstableProduct_mem J σ q hq f hf hu⟩) :=
  h.contribution P c (fun v => missing_unstable_factor σ hb hf hu v.val) hd

end Langlands.Stabilization.Geometric
