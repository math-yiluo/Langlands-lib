import Langlands.Endoscopy.Generic.OrdinaryCharts

/-! # Counting an ordinary image once on overlapping graphs -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory
universe u v

/-- Retain one index per point of the graph union. If there are no coincident
values at active indices, the original domains are retained exactly. -/
def GraphBranchesStatement : Prop :=
  ∀ {X : Type u} {Z : Type v} [Nonempty X] [TopologicalSpace X] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableEq Z]
    (dx : Measure X) (dz : Measure Z) (U : Set Z) [Nonempty U]
    {n : ℕ} (f : Fin n → X → Z) (A : Fin n → Set X) (w : Fin n → X → ℂ),
    MeasurableSet U →
    (∀ i, MeasurableEmbedding (f i) ∧ ContinuousOn (f i) (A i) ∧ dz.comap (f i) = dx ∧
      MeasurableSet (A i) ∧ Set.MapsTo (f i) (A i) U ∧ Measurable (w i) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ A i, ‖w i x‖ ≤ M) →
    ∃ b : Fin n → CartanBranch dx (dz.comap (Subtype.val : U → Z)),
      (∀ i, (b i).Inverts ∧ (b i).region ⊆ A i ∧ (b i).weight = w i ∧
        ContinuousOn (b i).param (b i).region ∧
        ∀ x ∈ (b i).region, ((b i).param x).val = f i x) ∧
      (∀ x (z : U), (∃ i, x ∈ A i ∧ f i x = z.val) ↔
        ∃! i, x ∈ (b i).region ∧ (b i).param x = z) ∧
      ((∀ x i j, x ∈ A i → x ∈ A j → f i x = f j x → i = j) →
        ∀ i, (b i).region = A i)

end Langlands.Endoscopy.Generic
