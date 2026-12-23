import Langlands.Stabilization.Geometric.ParabolicSplitting
import Langlands.Stabilization.Geometric.RelativePlaces

/-! # Eliminating places by relative geometric descent -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global Langlands.GMFamily
open scoped Classical RealInnerProductSpace

universe u

namespace Langlands.Stabilization.Geometric

variable {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]

/-- Common Euclidean realization for the descent coefficient. The local relative
space `X` embeds in the local Levi space orthogonal to the local centre. Pairing
with the global Levi space factors through the relative projection `π`. -/
structure DescentModel (π : X →ₗ[ℝ] Y) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  a : Submodule ℝ E
  b : Submodule ℝ E
  z : Submodule ℝ E
  t : Submodule ℝ E
  za : z ≤ a
  zt : z ≤ t
  ab : a ≤ b
  tb : t ≤ b
  embed : X →ₗ[ℝ] E
  inj : Function.Injective embed
  rel : ∀ x, embed x ∈ b ⊓ tᗮ
  pair : ∀ y ∈ a, ∃ l : Y →ₗ[ℝ] ℝ, ∀ x, ⟪y, embed x⟫ = l (π x)

namespace DescentModel

variable {π : X →ₗ[ℝ] Y} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (D : DescentModel π E)

omit [FiniteDimensional ℝ E] in
theorem mem_kernel_summand {x : X} (hx : π x = 0) : D.embed x ∈ D.b ⊓ D.aᗮ := by
  refine ⟨(D.rel x).1, (D.a.mem_orthogonal _).mpr fun y hy => ?_⟩
  obtain ⟨l, hl⟩ := D.pair y hy
  rw [hl, hx, map_zero]

/-- The local ambient coefficient is zero even when the local centre is larger
than the global centre. -/
theorem ambient_zero {x : X} (hne : x ≠ 0) (hx : π x = 0) : dDescent D.a D.z D.b D.t = 0 := by
  by_contra hd
  have hdis := ((measureFactor_ne_zero_iff
    (inf_le_inf_left D.b (Submodule.orthogonal_le D.za))
    (inf_le_inf_left D.b (Submodule.orthogonal_le D.zt))).mp hd).1
  have hz := Submodule.disjoint_def.mp hdis _ (D.mem_kernel_summand hx) (D.rel x)
  exact hne (D.inj (hz.trans (map_zero D.embed).symm))

omit [FiniteDimensional ℝ E] in
theorem levi_ne {x : X} (hne : x ≠ 0) (hx : π x = 0) : D.a ≠ D.b := by
  intro he
  have hm := D.mem_kernel_summand hx
  rw [he, Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
  exact hne (D.inj (hm.trans (map_zero D.embed).symm))

/-- The two parallel descent sums in (4.5) and (7.2), the stable sum (7.3),
or the necessary equality of Levi spaces from the auxiliary law (7.3′). -/
inductive Input : ℂ → Prop where
  | difference (s : Finset (Submodule ℝ E)) (I J : Submodule ℝ E → ℂ)
      (proper : ∀ L ∈ s, L ≠ D.t → J L = I L) :
      Input ((∑ L ∈ s, (dDescent D.a D.z D.b L : ℂ) * J L) -
        ∑ L ∈ s, (dDescent D.a D.z D.b L : ℂ) * I L)
  | stable (s : Finset (Submodule ℝ E)) (n : Submodule ℝ E → ℕ) (S : Submodule ℝ E → ℂ)
      (proper : ∀ L ∈ s, L ≠ D.t → S L = 0) :
      Input (∑ L ∈ s, (dDescent D.a D.z D.b L : ℂ) * (n L : ℂ)⁻¹ * S L)
  | auxiliary (w : ℂ) (necessary : w ≠ 0 → D.a = D.b) : Input w

theorem vanish {w : ℂ} (h : D.Input w) {x : X} (hne : x ≠ 0) (hx : π x = 0) : w = 0 := by
  cases h with
  | difference s I J proper =>
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun L hL => ?_)
    by_cases he : L = D.t
    · simp [he, D.ambient_zero hne hx]
    rw [proper L hL he]
  | stable s n S proper =>
    refine Finset.sum_eq_zero fun L hL => ?_
    by_cases he : L = D.t
    · simp [he, D.ambient_zero hne hx]
    rw [proper L hL he, mul_zero]
  | auxiliary w necessary => by_contra hn; exact D.levi_ne hne hx (necessary hn)

end DescentModel

variable {F : Type u} [Field F] [NumberField F]
  {M G : GroupScheme (Spec (CommRingCat.of F))}

/-- The distinguished places as a subset of the index type of the tensor factors. -/
def distinguished (V : Finset (Place F)) (i : M ⟶ G) : Finset V :=
  Finset.univ.filter fun v => v.val ∈ geometricPlaces V i

@[simp] theorem mem_distinguished {V : Finset (Place F)} (i : M ⟶ G) (v : V) :
    v ∈ distinguished V i ↔ v.val ∈ geometricPlaces V i := by
  simp only [distinguished, Finset.mem_filter, Finset.mem_univ, true_and]

namespace PlaceFactors

variable {ι : Type*} [Fintype ι] (D : PlaceFactors ι)

theorem term_zero_of_other {v w : ι} (hne : w ≠ v) (hw : D.ordinary w = 0) : D.term v = 0 := by
  unfold term
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hw, mul_zero]

theorem term_zero_of_weighted {v : ι} (h : D.weighted v = 0) : D.term v = 0 := by
  rw [term, h, zero_mul]

variable {V : Finset (Place F)} (i : M ⟶ G) (E : Type*) [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a principal stable datum the weighted comparison is needed only at the
unstable place. For the invariant difference and auxiliary terms use `False`. -/
def LocalComparison (D : PlaceFactors V) (u : V) (principal : Prop) : Prop :=
  (principal → D.ordinary u = 0) ∧
  (∀ v : V, ¬v.val.isRight → (principal → v = u) → D.weighted v = 0) ∧
  (∀ v : V, v.val.isRight → (principal → v = u) →
    ∃ B : DescentModel (projectRelative (algebraBaseMap F (AtPlace F v.val)) i) E,
      B.Input (D.weighted v))

variable {i E}

theorem LocalComparison.omitted {D : PlaceFactors V} {u : V} {principal : Prop}
    (h : LocalComparison i E D u principal)
    (hs : ∀ v : V, v.val.isRight →
      Function.Surjective (projectRelative (algebraBaseMap F (AtPlace F v.val)) i))
    (v : V) (hv : v ∉ distinguished V i) : D.term v = 0 := by
  by_cases active : principal → v = u
  · apply term_zero_of_weighted
    by_cases hf : v.val.isRight
    · obtain ⟨x, hne, hx⟩ := exists_ne_zero_of_notMem_geometricPlaces i v.property hf (hs v hf)
        (fun hm => hv ((mem_distinguished i v).mpr hm))
      obtain ⟨B, hB⟩ := h.2.2 v hf active
      exact B.vanish hB hne hx
    exact h.2.1 v hf active
  push Not at active
  exact D.term_zero_of_other (Ne.symm active.2) (h.1 active.1)

end PlaceFactors
end Langlands.Stabilization.Geometric
