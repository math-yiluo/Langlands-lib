import Langlands.Endoscopy.Generic.OrdinaryCharts

/-! # Branches from one Cartan into a disjoint family of measured spaces -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory
universe u v

/-- Realize a weighted relation with an open parameter set by measured
branches. Distinctness on each target component guarantees open regions. -/
def CartanFamiliesStatement : Prop :=
  ∀ {X : Type u} [Nonempty X] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {m : ℕ} {Y : Fin m → Type v} [∀ j, TopologicalSpace (Y j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    [MeasurableSpace (Sigma Y)] [BorelSpace (Sigma Y)] [MeasurableEq (Sigma Y)]
    (dx : Measure X) (dy : ∀ j, Measure (Y j)) (U : Set (Sigma Y)) [Nonempty U]
    (R : X → U → Prop) (W : X → U → ℂ) (distinct : Prop), IsOpen U →
    (∀ j, ∃ (n : ℕ) (e : Fin n → X ≃ₜ Y j) (A : Fin n → Set X) (w : Fin n → X → ℂ),
      (∀ k, IsOpen (A k) ∧ MeasurePreserving (e k) dx (dy j) ∧ Measurable (w k) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ A k, ‖w k x‖ ≤ M) ∧
        ∀ x ∈ A k, ∀ z : U, Sigma.mk j (e k x) = z.val → w k x = W x z) ∧
      (∀ x y (h : Sigma.mk j y ∈ U), R x ⟨⟨j,y⟩,h⟩ ↔ ∃ k, x ∈ A k ∧ e k x = y) ∧
      (distinct → ∀ x k l, x ∈ A k → x ∈ A l → e k x = e l x → k = l)) →
    ∃ (n : ℕ) (b : Fin n → CartanBranch dx
      ((Measure.sum fun j => (dy j).map (Sigma.mk j : Y j → Sigma Y)).comap (Subtype.val : U → Sigma Y))),
      (∀ k, (b k).Inverts ∧ ContinuousOn (b k).param (b k).region ∧
        (distinct → IsOpen (b k).region) ∧
        ∀ x ∈ (b k).region, R x ((b k).param x) ∧ (b k).weight x = W x ((b k).param x)) ∧
      ∀ x z, R x z ↔ ∃! k, x ∈ (b k).region ∧ (b k).param x = z

end Langlands.Endoscopy.Generic
