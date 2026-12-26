import Langlands.Endoscopy.CoTempered.StarGeometricProjection
import Langlands.Representation.Filtration.ExactConstituentExtraction

/-! # Reindexing the simple constituents of a geometric filtration -/

namespace Langlands.Endoscopy.CoTempered
open CategoryTheory StarGeometricProjection
universe g h r i j

/-- Refine a filtration by specified families of simple grades. In the exact
functor case, use families in the images of the given simple constituents. -/
def StarSeriesRefinementStatement : Prop :=
  (∀ {G : Type h} [Group G] {X : Rep.{r} ℂ G} {n : ℕ} (s : ObjectRepFiltration X n)
      (β : Fin n → Type j) (Y : ∀ k, β k → Rep.{r} ℂ G),
    (∀ k, ListsFactors (s.gradedRepresentation k) (Y k)) →
      ListsFactors X (fun p : Σ k, β k => Y p.1 p.2)) ∧
  (∀ {G : Type g} [Group G] [TopologicalSpace G] {H : Type h} [Group H] [TopologicalSpace H]
      (F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,h,r} ℂ H) [F.PreservesZeroMorphisms],
    Derivative.Mirabolic.MapsShortExactIntertwiners F →
    ∀ {ι : Type i} {X : SmoothRep.{0,g,r} ℂ G} (A : ι → SmoothRep.{0,g,r} ℂ G)
      (β : ι → Type j) (Y : ∀ k, β k → Rep.{r} ℂ H),
    ListsFactors X.obj (fun k => (A k).obj) →
    (∀ k, ListsFactors (F.obj (A k)).obj (Y k)) →
      ListsFactors (F.obj X).obj (fun p : Σ k, β k => Y p.1 p.2))

end Langlands.Endoscopy.CoTempered
