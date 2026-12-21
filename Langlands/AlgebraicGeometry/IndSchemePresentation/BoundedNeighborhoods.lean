import Langlands.AlgebraicGeometry.IndSchemeTopology

/-! # Bounded open neighborhoods of ind-scheme stages -/

universe u v w
open CategoryTheory AlgebraicGeometry

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)

/-- The image of the rational points of stage `n` in the full point set. -/
def stageRange (n : ℕ) : Set (F.obj (CommAlgCat.of K K)) :=
  Set.range (P.points n (CommAlgCat.of K K))

/-- Each stage admits a neighborhood in the final topology contained in a stage. -/
def HasBoundedNeighborhoods : Prop :=
  letI := P.geometricTopology
  ∀ n, ∃ (U : Set (F.obj (CommAlgCat.of K K))) (m : ℕ),
    IsOpen U ∧ P.stageRange n ⊆ U ∧ U ⊆ P.stageRange m

/-- A cover by translates of a stage, with only finitely many translates meeting
any given stage. No group law on the indexing type is needed. -/
def IsStageCover {ι : Type w} (τ : ι → (F ≅ F)) (d : ℕ) : Prop :=
  let T := fun i => (τ i).hom.app (CommAlgCat.of K K) '' P.stageRange d
  (∀ x, ∃ i, x ∈ T i) ∧ ∀ n, {i | ((P.stageRange n) ∩ T i).Nonempty}.Finite

/-- Stage images are closed, natural transformations send stages into stages,
and a cover by translates meeting each stage only finitely often gives bounded
open neighborhoods. -/
def BoundedNeighborhoodsStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F), P.FiniteType →
    letI := P.geometricTopology
    (∀ n, IsClosed (P.stageRange n)) ∧
    (∀ {G : CommAlgCat.{u} K ⥤ Type v}
      (Q : IndSchemePresentation (k := CommRingCat.of K) G) (α : F ⟶ G) (n : ℕ),
      ∃ m, α.app (CommAlgCat.of K K) '' P.stageRange n ⊆ Q.stageRange m) ∧
    ∀ {ι : Type w} (τ : ι → (F ≅ F)) (d : ℕ), P.IsStageCover τ d → P.HasBoundedNeighborhoods

end Langlands.IndSchemePresentation
