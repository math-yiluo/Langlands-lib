import Langlands.Endoscopy.Tempered.FrameMassStatement

/-! # Uniqueness of the local stabilizer mass in fixed coordinates -/

namespace Langlands.Endoscopy.Generic
open MeasureTheory Tempered
universe g y b

/-- A fixed ambient and quotient measure determine the local stabilizer mass
for a given chart, frame and coordinate measure. -/
def FrameMassUniqueStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    {B : Type b} [Zero B] [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B]
    [TotallyDisconnectedSpace B] [MeasurableSpace B]
    (T : OrbitTerm μ Y) (e : Y → G) (C : B → Y) (db : Measure B)
    [db.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts db] (a b : ℂ),
    T.FrameMass e C db a → T.FrameMass e C db b → a = b

end Langlands.Endoscopy.Generic
