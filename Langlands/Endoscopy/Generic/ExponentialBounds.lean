import Langlands.Endoscopy.Generic.SliceDifferential
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart

/-! # First-order estimates in exponential coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter NormedSpace
open scoped _root_.Topology Asymptotics
universe f g v y

/-- A local exponential realization gives the strict derivative of the
product in coordinates and both norm comparisons needed for twisted tests. -/
def ExponentialBoundsStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type y} [NormedAddCommGroup E] [NormedSpace F E]
    (i : E →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph E G),
    Topology.IsEmbedding i → Function.Injective ρ → 0 ∈ e.source →
    (∀ x ∈ e.source, ρ (e x) = exp (i x)) →
    ChartAddition F e ∧
    (fun v => v) =O[𝓝 0] (fun v => ρ (e v) - 1) ∧
    (fun v => ρ (e v) - 1) =O[𝓝 0] (fun v => v)

end Langlands.Endoscopy.Generic
