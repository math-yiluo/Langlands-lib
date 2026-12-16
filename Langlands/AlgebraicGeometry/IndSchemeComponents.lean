import Langlands.AlgebraicGeometry.IndSchemeTopology

/-! # Detecting connected components at finite type stages -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)

/-- The topology on rational points induced from the Zariski space of the stage. -/
@[instance_reducible] def stageTopology (n : ℕ) : TopologicalSpace (P.StagePoints n) :=
  TopologicalSpace.induced (P.stageValue n) inferInstance

/-- Two points admit lifts in a common connected component of the rational
points of the indicated stage. -/
def sameStageComponent (n : ℕ) (x y : F.obj (CommAlgCat.of K K)) : Prop :=
  letI := P.stageTopology n
  ∃ a b : P.StagePoints n, P.points n _ a = x ∧ P.points n _ b = y ∧ b ∈ connectedComponent a

/-- For a presentation by finite type schemes over a field, connected components
of field points are open and membership is witnessed at a single stage. -/
def GeometricComponentsStatement : Prop :=
  ∀ {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F), P.FiniteType →
    letI := P.geometricTopology
    ∀ x : F.obj (CommAlgCat.of K K), IsOpen (connectedComponent x) ∧
      ∀ y, y ∈ connectedComponent x ↔ ∃ n, P.sameStageComponent n x y

end Langlands.IndSchemePresentation
