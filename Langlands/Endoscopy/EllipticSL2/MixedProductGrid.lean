import Langlands.Endoscopy.EllipticSL2.MixedProductSampling

/-! # Sampling mixed transfer in the test family and the rational rows -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false

section Sampling
variable {X Y α β : Type*} {m n : ℕ}

/-- The selected rows distinguish the two spaces of finite sums on the given supports. -/
def RowSamples (s : Finset α) (u : Finset β) (A : α → Y → ℂ) (B : β → Y → ℂ)
    (V : Fin n → Y) : Prop :=
  ∀ (l : α →₀ ℂ) (q : β →₀ ℂ), l.support ⊆ s → q.support ⊆ u →
    (∀ j, Finsupp.linearCombination ℂ A l (V j) = Finsupp.linearCombination ℂ B q (V j)) →
      Finsupp.linearCombination ℂ A l = Finsupp.linearCombination ℂ B q

/-- The selected members of the family determine comparisons of any two linear forms. -/
def FamilySamples (P : X → α →₀ ℂ) (Q : X → β →₀ ℂ) (U : Fin m → X) : Prop :=
  ∀ (A : α → ℂ) (B : β → ℂ),
    (∀ i, Finsupp.linearCombination ℂ A (P (U i)) = Finsupp.linearCombination ℂ B (Q (U i))) →
    ∀ x, Finsupp.linearCombination ℂ A (P x) = Finsupp.linearCombination ℂ B (Q x)

private theorem separate_span {ι : Type*} [Fintype ι] (F : ι → X → ℂ) :
    ∃ n ≤ Fintype.card ι, ∃ V : Fin n → X,
      ∀ f ∈ Submodule.span ℂ (Set.range F), ∀ g ∈ Submodule.span ℂ (Set.range F),
        (∀ i, f (V i) = g (V i)) → f = g := by
  obtain ⟨n, hn, V, L, he⟩ := sample_span F
  refine ⟨n, hn, V, fun f hf g hg h => funext fun x => ?_⟩
  have eq : f ∘ V = g ∘ V := funext h
  rw [he f hf x, he g hg x, eq]

private theorem rows_mem {s : Finset α} {A : α → Y → ℂ} {l : α →₀ ℂ}
    (D : Submodule ℂ (Y → ℂ)) (h : ∀ i ∈ s, A i ∈ D) (hl : l.support ⊆ s) :
    Finsupp.linearCombination ℂ A l ∈ D := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact D.sum_mem fun i hi => D.smul_mem _ (h i (hl hi))

theorem exists_rowSamples (s : Finset α) (u : Finset β) (A : α → Y → ℂ) (B : β → Y → ℂ) :
    ∃ n ≤ s.card + u.card, ∃ V : Fin n → Y, RowSamples s u A B V := by
  let F : (↥s ⊕ ↥u) → Y → ℂ := Sum.elim (fun i => A i.val) (fun i => B i.val)
  obtain ⟨n, hn, V, h⟩ := separate_span F
  refine ⟨n, by simpa only [Fintype.card_sum, Fintype.card_coe] using hn, V,
    fun l q hl hq => h _ (rows_mem _ ?_ hl) _ (rows_mem _ ?_ hq)⟩
  · exact fun i hi => Submodule.subset_span ⟨Sum.inl ⟨i, hi⟩, rfl⟩
  · exact fun i hi => Submodule.subset_span ⟨Sum.inr ⟨i, hi⟩, rfl⟩

private theorem coeffs_mem {s : Finset α} {P : X → α →₀ ℂ}
    (D : Submodule ℂ (X → ℂ)) (h : ∀ i ∈ s, (fun x => P x i) ∈ D)
    (hP : ∀ x, (P x).support ⊆ s) (A : α → ℂ) :
    (fun x => Finsupp.linearCombination ℂ A (P x)) ∈ D := by
  have eq : (fun x => Finsupp.linearCombination ℂ A (P x)) =
      ∑ i ∈ s, A i • (fun x => P x i) := by
    funext x
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hP x) _ (by simp)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [eq]
  exact D.sum_mem fun i hi => D.smul_mem _ (h i hi)

theorem exists_familySamples (s : Finset α) (u : Finset β) (P : X → α →₀ ℂ)
    (Q : X → β →₀ ℂ) (hP : ∀ x, (P x).support ⊆ s) (hQ : ∀ x, (Q x).support ⊆ u) :
    ∃ m ≤ s.card + u.card, ∃ U : Fin m → X, FamilySamples P Q U := by
  let F : (↥s ⊕ ↥u) → X → ℂ := Sum.elim (fun i x => P x i.val) (fun i x => Q x i.val)
  obtain ⟨m, hm, U, h⟩ := separate_span F
  refine ⟨m, by simpa only [Fintype.card_sum, Fintype.card_coe] using hm, U,
    fun A B he => congrFun (h _ (coeffs_mem _ ?_ hP A) _ (coeffs_mem _ ?_ hQ B) he)⟩
  · exact fun i hi => Submodule.subset_span ⟨Sum.inl ⟨i, hi⟩, rfl⟩
  · exact fun i hi => Submodule.subset_span ⟨Sum.inr ⟨i, hi⟩, rfl⟩

theorem FamilySamples.grid_iff {s : Finset α} {u : Finset β} {A : α → Y → ℂ} {B : β → Y → ℂ}
    {P : X → α →₀ ℂ} {Q : X → β →₀ ℂ} {U : Fin m → X} {V : Fin n → Y}
    (h : FamilySamples P Q U) (hv : RowSamples s u A B V)
    (hp : ∀ i, (P (U i)).support ⊆ s) (hq : ∀ i, (Q (U i)).support ⊆ u) :
    (∀ x, Finsupp.linearCombination ℂ A (P x) = Finsupp.linearCombination ℂ B (Q x)) ↔
      ∀ i j, Finsupp.linearCombination ℂ A (P (U i)) (V j) =
        Finsupp.linearCombination ℂ B (Q (U i)) (V j) := by
  refine ⟨fun he i j => congrFun (he (U i)) (V j), fun he x => funext fun y => ?_⟩
  have hy (i) := congrFun (hv _ _ (hp i) (hq i) (he i)) y
  have hh := h (fun a => A a y) (fun b => B b y)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
    at hh hy ⊢
  exact hh hy x

end Sampling

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology
variable {K : Type} [Field K] [NumberField K] {I X : Type*} [Fintype I]
  (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)}
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (N : Choices d S) (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) (dt : ∀ i, Measure (Torus (radicands r d i)))

/-- Select family members first. Only their combined supports are needed in the row bound. -/
theorem FamilySamples.exists_rows (W : Set (Coordinates S)) {m : ℕ}
    {P : X → Source I S →₀ ℂ} {Q : X → Target r d S →₀ ℂ} {U : Fin m → X}
    (h : FamilySamples P Q U) (s : Finset (Source I S)) (u : Finset (Target r d S))
    (hp : ∀ i, (P (U i)).support ⊆ s) (hq : ∀ i, (Q (U i)).support ⊆ u) :
    ∃ n ≤ s.card + u.card, ∃ V : Fin n → Row d W,
      ((∀ x, RegularAgreement r N a t μ dt W (P x) (Q x)) ↔
        ∀ i j, Finsupp.linearCombination ℂ (groupRows r N a t μ dt W) (P (U i)) (V j) =
          Finsupp.linearCombination ℂ (rows r d W) (Q (U i)) (V j)) := by
  obtain ⟨n, hn, V, hv⟩ := exists_rowSamples s u (groupRows r N a t μ dt W) (rows r d W)
  exact ⟨n, hn, V, h.grid_iff hv hp hq⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
