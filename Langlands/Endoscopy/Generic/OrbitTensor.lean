import Langlands.Endoscopy.Tempered.OrbitMatchingStatement
import Langlands.HarmonicAnalysis.Distribution.TensorProduct

/-! # Products of terms in orbital matching equations -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory ActionOrbital

universe g h

/-- Volume cut out on a left stabilizer quotient by an ambient set. -/
def orbitVolume {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {Y : Type} [TopologicalSpace Y]
    [MulAction G Y] (A : OrbitTerm μ Y) (U : Set Y) : ENNReal :=
  letI := A.space
  A.ν (orbitFunction G A.x id ⁻¹' U)

/-- A term on the product with both its distribution and quotient volumes
normalized by the two given terms. -/
def TensorTerm {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    [SecondCountableTopology G] [SecondCountableTopology H]
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    [MulAction G Y] [MulAction H Z] [MulAction (G × H) (Y × Z)]
    (A : OrbitTerm μ Y) (B : OrbitTerm ν Z) (T : OrbitTerm (μ.prod ν) (Y × Z)) : Prop :=
  T.x = (A.x, B.x) ∧ T.weight = A.weight * B.weight ∧
  T.integral = Distribution.tensor A.integral B.integral ∧
  ∀ U V, orbitVolume T (U ×ˢ V) = orbitVolume A U * orbitVolume B V

/-- The product quotient exists with the required normalization. -/
def OrbitTensorStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    [LocallyCompactSpace Y] [LocallyCompactSpace Z]
    [TotallyDisconnectedSpace Y] [TotallyDisconnectedSpace Z]
    [MulAction G Y] [MulAction H Z] [MulAction (G × H) (Y × Z)]
    [ContinuousSMul G Y] [ContinuousSMul H Z],
    (∀ (g : G × H) (x : Y × Z), g • x = (g.1 • x.1, g.2 • x.2)) →
    ∀ (A : OrbitTerm μ Y) (B : OrbitTerm ν Z), ∃ T, TensorTerm A B T

end Langlands.Endoscopy.Generic
