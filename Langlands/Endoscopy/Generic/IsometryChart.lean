import Langlands.Endoscopy.Generic.CayleyVolume

/-! # Cayley charts for simultaneous isometries -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.Generic
universe g

/-- A group locally defined by isometry equations admits a Cayley volume
chart on the space of solutions of the infinitesimal equations. -/
def IsometryChartStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F]
    {V : Type} [NormedAddCommGroup V] [NormedSpace F V] [IsUltrametricDist V] [ProperSpace V]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G]
    {ι : Type} (b : ι → A) (σ : A →+ A)
    (ρ : G →* A) (i : V →L[F] A) (p : A →L[F] V),
    σ 1 = 1 → (∀ a c, σ (a * c) = σ c * σ a) →
    IsEmbedding ρ → Function.LeftInverse p i →
    (∀ᶠ z in 𝓝 (1 : A), z ∈ Set.range ρ ↔ ∀ j, σ z * b j * z = b j) →
    (∀ x, x ∈ Set.range i ↔ ∀ j, σ x * b j + b j * x = 0) →
    ∃ e : OpenPartialHomeomorph V G, 0 ∈ e.source ∧ e 0 = 1 ∧ LocalHaarChart e ∧
      ∀ᶠ y in 𝓝 (0 : V), ρ (e y) * (1 - i y) = 1 + i y

end Langlands.Endoscopy.Generic
