import Langlands.Endoscopy.Tempered.FrameMassStatement
import Langlands.Endoscopy.Tempered.DiscriminantRayStatement

/-! # Normalizing a stabilizer while preserving its weighted orbital integral -/

noncomputable section
open scoped NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MulAction

universe g b

/-- Absorb the positive frame coefficient into the quotient measure with
an inverse adjustment of the weight. -/
def NormalizeFrameStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    {B : Type b} [Zero B] [TopologicalSpace B] [MeasurableSpace B]
    (T : OrbitTerm μ Y) (e : Y → G) (C : B → Y) (db : Measure B) (a : ℝ≥0),
    a ≠ 0 → T.FrameMass e C db (a : ℂ) →
    letI := T.space
    ∃ U : OrbitTerm μ Y, U.x = T.x ∧
      U.quotientMeasure = ⟨stabilizer G T.x, T.space, a • T.ν⟩ ∧
      U.FrameMass e C db 1 ∧ U.weight = T.weight / (a : ℂ) ∧
      U.integral = (a : ℂ) • T.integral ∧ U.weight • U.integral = T.weight • T.integral

end Langlands.Endoscopy.Tempered
