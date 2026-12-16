import Langlands.AlgebraicGeometry.IndSchemePresentation

/-! # The final Zariski topology on geometric points of a sequential presentation -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)

/-- Rational points of a stage over the ground field. -/
abbrev StagePoints (n : ℕ) :=
  (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ P.X n

/-- The image of the unique point of the spectrum of the ground field. -/
def stageValue (n : ℕ) (x : P.StagePoints n) : (P.X n).left :=
  x.left (IsLocalRing.closedPoint K)

/-- The final topology of the stage maps from the rational points, each with
its induced Zariski topology. -/
@[instance_reducible] def geometricTopology : TopologicalSpace (F.obj (CommAlgCat.of K K)) :=
  ⨆ n, TopologicalSpace.coinduced (P.points n (CommAlgCat.of K K))
    (TopologicalSpace.induced (P.stageValue n) inferInstance)

/-- Openness can be tested on the stages. If each stage is of finite type over
an algebraically closed field and has only finitely many rational points, the
space of points is discrete and the nonempty presentation has dimension zero. -/
def GeometricTopologyStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F),
    letI := P.geometricTopology
    (∀ U : Set (F.obj (CommAlgCat.of K K)), IsOpen U ↔ ∀ n,
      ∃ V : Set (P.X n).left, IsOpen V ∧
        P.stageValue n ⁻¹' V = P.points n (CommAlgCat.of K K) ⁻¹' U) ∧
    (P.FiniteType → (∀ n, Finite (P.StagePoints n)) →
      DiscreteTopology (F.obj (CommAlgCat.of K K)) ∧ P.dim ≤ 0 ∧
      (Nonempty (F.obj (CommAlgCat.of K K)) → P.dim = 0))

end Langlands.IndSchemePresentation
