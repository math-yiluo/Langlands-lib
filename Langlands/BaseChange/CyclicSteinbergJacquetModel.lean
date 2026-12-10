import Langlands.BaseChange.CyclicSteinbergColumnTrace
import Langlands.BaseChange.CyclicSteinbergJacquetFiltration

/-!
# The function model of the cyclic Steinberg Jacquet module

The functorial Jacquet filtration uses the smooth external tensor of the
inducing rows. The normalized product induction of the same rows gives the
same underlying algebraic representation.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric FiniteTensor CyclicPrincipalSeriesRowFactorization
open Unramified CategoryTheory

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

private theorem jacquetInductionFunctor_obj_externalSmoothObject
    (T : F.TopologicalData) {n : ℕ} (B C : BlockShape n) :
    letI := T.topology
    ∀ A : ∀ i, SmoothRep.{0, u, v} ℂ (GeneralLinear (B.size i) F.Carrier),
      (jacquetInductionFunctor T B C).obj (externalSmoothObject A) =
        Rep.of (T.normalizedJacquet C
          (T.normalizedProductInduced B (fun i => (A i).representation))) := by
  intro A
  rfl

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

variable (F) {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ) (C : BlockShape (m + 1))

set_option maxHeartbeats 6000000 in
/-- The Jacquet action in the filtration is the Jacquet action on the
normalized product induction used to define the cyclic Steinberg representation. -/
theorem cyclicSteinbergJacquetRep_eq :
    cyclicSteinbergJacquetRep.{u, v} F h ζ C =
      Rep.of ((T).normalizedJacquet C (CyclicSteinbergColumnTrace.inducedSteinberg.{u, v} F h ζ)) := by
  unfold cyclicSteinbergJacquetRep cyclicSteinbergInducingTensor
  rw [jacquetInductionFunctor_obj_externalSmoothObject]
  unfold CyclicSteinbergColumnTrace.inducedSteinberg
  dsimp (config := { instances := true }) only [steinbergSourceRow, SmoothRep.twist,
    SmoothRep.representation, SmoothRep.of, Rep.of, rowShape, BlockShape.rankCast, BlockShape.uniform]

/-- The table filtration on the normalized Jacquet module of the function
model of cyclic Steinberg induction. -/
def CyclicSteinbergJacquetModelStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) {m r d : ℕ}
    (h : m + 1 = r * (d + 1)) (ζ : ℂˣ) (C : BlockShape (m + 1)),
    ∃ (k : ℕ) (e : Fin k ≃ MinimalRepresentatives (rowShape h) C)
      (s : ObjectRepFiltration
        (Rep.of ((T).normalizedJacquet C (CyclicSteinbergColumnTrace.inducedSteinberg.{u, v} F h ζ))) k),
      ∀ j, Nonempty ((s.gradedRepresentation j).ρ.Equiv
        (steinbergTableRepresentation.{u, v} F h ζ (e j)))

set_option maxHeartbeats 6000000 in
theorem cyclicSteinbergJacquetModel : CyclicSteinbergJacquetModelStatement.{u, v} := by
  intro p hp F m r d h ζ C
  rw [← cyclicSteinbergJacquetRep_eq F h ζ C]
  exact cyclicSteinbergJacquetFiltration.{u, v} p F h ζ C

end Langlands.BaseChange.CyclicJacquetTableRefinement
