import Langlands.Endoscopy.Tempered.OrbitCellStatement
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart

/-! # Exponential representatives for small orbit patches -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace

universe f g y v

/-- Near a point admitting a continuous local section of the orbit map, the orbit
inside a shrinking additive cell is exactly the orbit of the corresponding
exponential lattice, provided the two lattices match under the differential. -/
def OrbitPatchLiftStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [CompleteSpace Y]
    [FiniteDimensional F Y] [MulAction G Y]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →ₗ[F] Y) (L B : AddSubgroup Y) (t : ℕ → Fˣ),
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 →
    (∀ m ∈ e.source, ρ (e m) = exp (i m)) →
    (∀ g : G, i (g • x) = ρ g * i x * ρ g⁻¹) →
    (∀ m, i (d m) = i x * i m - i m * i x) →
    (∃ a : Y → G, a x = 1 ∧ ContinuousAt a x ∧
      ∀ᶠ y in 𝓝 x, y ∈ MulAction.orbit G x → a y • x = y) →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    IsOpen (B : Set Y) → IsCompact (B : Set Y) →
    (∀ s : Fˣ, ∀ m, d m ∈ scaledSubgroup B s ↔
      m ∈ scaledSubgroup L s ⊔ (LinearMap.ker d).toAddSubgroup) →
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    ∀ᶠ n in atTop, ∀ g : G, g⁻¹ • x - x ∈ scaledSubgroup B (t n) ↔
      ∃ k ∈ e '' (scaledSubgroup L (t n) : Set Y), k⁻¹ • x = g⁻¹ • x

end Langlands.Endoscopy.Tempered
