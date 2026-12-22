import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart

/-! # Sections transverse to an adjoint orbit -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace

universe f v g y b

/-- A submersive system of invariants whose infinitesimal fiber is the
commutator space gives a local section up to arbitrarily small conjugacy. -/
def TransverseSectionStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [CompleteSpace Y] [MulAction G Y]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B] [FiniteDimensional F B]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →L[F] Y) (χ : Y → B) (q : Y →L[F] B),
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 →
    (∀ m ∈ e.source, ρ (e m) = exp (i m)) →
    (∀ (g : G) z, i (g • z) = ρ g * i z * ρ g⁻¹) →
    (∀ m, i (d m) = i x * i m - i m * i x) →
    (∀ (g : G) z, χ (g • z) = χ z) → HasStrictFDerivAt χ q x →
    q.range = ⊤ → q.ker ≤ d.range →
    ∃ η : B → Y, η (χ x) = x ∧ ContinuousAt η (χ x) ∧
      (∀ᶠ b in 𝓝 (χ x), χ (η b) = b) ∧
      ∀ K : Set G, K ∈ 𝓝 (1 : G) → ∀ᶠ y in 𝓝 x, ∃ k ∈ K, k • η (χ y) = y

end Langlands.Endoscopy.Tempered
