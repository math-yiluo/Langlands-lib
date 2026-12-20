import Langlands.Endoscopy.Tempered.TangentAverageStatement
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart

/-! # Commutator directions in an exponential chart -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace

universe g a

/-- In an exponential chart intertwining the action with conjugation,
every commutator is a first-order orbit direction, uniformly as the
base point approaches the given center. -/
def ExponentialDirectionStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    {A : Type a} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [ContinuousSMul F Y]
    [MulAction G Y] (i : Y →ₗ[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G),
    Topology.IsEmbedding i → Continuous ρ → 0 ∈ e.source → e 0 = 1 →
    (∀ x ∈ e.source, ρ (e x) = exp (i x)) →
    (∀ g : G, ∀ y : Y, i (g • y) = ρ g * i y * ρ g⁻¹) →
    ∀ p : Fˣ, Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
      ∀ X z u : Y, i u = i X * i z - i z * i X → OrbitDirection G p z u

end Langlands.Endoscopy.Tempered
