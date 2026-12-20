import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.Analysis.Normed.Algebra.Exponential
import Langlands.HarmonicAnalysis.LinearHaarScaling

/-! # Modular character in exponential coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure NormedSpace

universe f g y v

/-- The modular character is the absolute determinant of the conjugation action
on the linear space of an exponential chart. -/
def ExponentialModulusStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y]
    [FiniteDimensional F Y] [IsModuleTopology F Y]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G),
    Topology.IsEmbedding i → Function.Injective ρ → 0 ∈ e.source → e 0 = 1 →
    (∀ x ∈ e.source, ρ (e x) = exp (i x)) →
    ∀ (g : G) (T : Y ≃ₗ[F] Y), (∀ x, i (T x) = ρ g * i x * ρ g⁻¹) →
      modularCharacter g = distribHaarChar F (LinearEquiv.det T)

end Langlands.Endoscopy.Tempered
