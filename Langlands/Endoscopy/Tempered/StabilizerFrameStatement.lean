import Langlands.Endoscopy.Tempered.FrameMassStatement
import Langlands.Endoscopy.Tempered.ExponentialHaarStatement

/-! # Stabilizer Haar measure in arbitrary linear centralizer coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open NormedSpace MeasureTheory HarmonicAnalysis

universe f g y b v

/-- For an orbit term, a linear frame of its Lie centralizer and an exponential
chart, the stabilizer mass exists and transforms by the absolute determinant. -/
def StabilizerFrameStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [MulAction G Y]
    {R : Type v} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
    [IsUltrametricDist B] [MeasurableSpace B] [BorelSpace B]
    (db : Measure B) [db.IsAddHaarMeasure] (T : OrbitTerm μ Y) (i : Y →L[F] R) (ρ : G →* R)
    (e : OpenPartialHomeomorph Y G) (C : B →L[F] Y),
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, ρ (e z) = exp (i z)) →
    (∀ g : G, i (g • T.x) = ρ g * i T.x * ρ g⁻¹) → Function.Injective C →
    (∀ z, Commute (i z) (i T.x) ↔ z ∈ C.range) →
    ∃ r : ℝ, 0 < r ∧ T.FrameMass e C db (r : ℂ) ∧
      ∀ L : B ≃ₗ[F] B, T.FrameMass e (C ∘ L) db ((r : ℂ) * dilationRadius (LinearEquiv.det L))

end Langlands.Endoscopy.Tempered
