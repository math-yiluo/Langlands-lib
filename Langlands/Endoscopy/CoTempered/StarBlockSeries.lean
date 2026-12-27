import Langlands.Endoscopy.CoTempered.StarSeriesRefinement

/-! # Refining both endpoint blocks of a geometric filtration -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open StarGeometricProjection
universe g r

/-- A composition series with two endpoint blocks and an optional family
of middle blocks, allowing several simple factors in each endpoint. -/
def StarBlockSeriesStatement : Prop :=
  ∀ {G : Type g} [Group G] {X : Rep.{r} ℂ G} {l : ℕ} (s : ObjectRepFiltration X l)
    {ι : Type} (n : Option (Option ι) → ℕ)
    (Y : ∀ x, Fin (n x) → Rep.{r} ℂ G) {i j : Fin l}, i ≠ j →
    ListsFactors (s.gradedRepresentation i) (Y none) →
    ListsFactors (s.gradedRepresentation j) (Y (some none)) →
    ((IsEmpty ι ∧ ∀ k, k ≠ i → k ≠ j → Subsingleton (s.gradedRepresentation k)) ∨
      ∃ p, p ≠ i ∧ p ≠ j ∧ ListsFactors (s.gradedRepresentation p)
        (fun a : Σ x, Fin (n (some (some x))) => Y (some (some a.1)) a.2) ∧
        ∀ k, k ≠ i → k ≠ j → k ≠ p → Subsingleton (s.gradedRepresentation k)) →
    ListsFactors X (fun a : Σ x, Fin (n x) => Y a.1 a.2)

end Langlands.Endoscopy.CoTempered
