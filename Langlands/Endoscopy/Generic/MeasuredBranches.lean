import Langlands.Endoscopy.Generic.OrdinaryCharts

/-! # Restriction of measured embeddings to Cartan branches -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory
universe u v

/-- Restrict a measured embedding to a piece landing in a parameter set.
The parameter measure is the pullback along the subtype inclusion. -/
def RestrictionBranches : Prop :=
  ∀ {X : Type u} {Z : Type v} [Nonempty X] [TopologicalSpace X] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Z] (dx : Measure X) (dz : Measure Z)
    (U : Set Z) [Nonempty U] (f : X → Z) (A : Set X) (w : X → ℂ),
    MeasurableSet U → MeasurableEmbedding f → ContinuousOn f A → dz.comap f = dx →
    MeasurableSet A → Set.MapsTo f A U → Measurable w →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ A, ‖w x‖ ≤ M) →
    ∃ b : CartanBranch dx (dz.comap (Subtype.val : U → Z)), b.Inverts ∧
      b.region = A ∧ b.weight = w ∧ ContinuousOn b.param A ∧
      ∀ x ∈ A, (b.param x).val = f x

/-- The restriction construction applies to maps into a single component
of a disjoint union equipped with the sum of the component measures. -/
def MeasuredBranchesStatement : Prop :=
  RestrictionBranches.{u,v} ∧
  ∀ {n : ℕ} {Y : Fin n → Type v} [∀ i, MeasurableSpace (Y i)]
    {Z : Type v} [MeasurableSpace Z] (dy : ∀ i, Measure (Y i))
    (s : ∀ i, Y i → Z), (∀ i, MeasurableEmbedding (s i)) →
    (∀ i j x y, s i x = s j y → i = j) →
    ∀ i {X : Type u} [MeasurableSpace X] (dx : Measure X) (e : X → Y i),
      MeasurableEmbedding e → MeasurePreserving e dx (dy i) →
      (Measure.sum fun j => (dy j).map (s j)).comap (s i ∘ e) = dx

end Langlands.Endoscopy.Generic
