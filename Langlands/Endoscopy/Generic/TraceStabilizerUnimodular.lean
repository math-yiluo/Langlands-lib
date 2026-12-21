import Langlands.Endoscopy.Generic.IsometryChart

/-! # Unimodularity of centralizers in a skew space -/

noncomputable section
open Filter Topology MeasureTheory MulAction
namespace Langlands.Endoscopy.Generic
universe g

/-- A cyclic trace compatible with an involution supplies invariant
volumes for the stabilizers of all skew elements. -/
def TraceStabilizerUnimodularStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {V : Type} [NormedAddCommGroup V] [NormedSpace F V] [IsUltrametricDist V]
    [FiniteDimensional F V]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G]
    [DistribMulAction G V] [SMulCommClass G F V]
    (b : A) (σ : A →+ A) (ρ : G →* A) (i : V →ₗ[F] A) (tr : A →ₗ[F] F) (x : V),
    IsUnit b → σ 1 = 1 → (∀ a c, σ (a * c) = σ c * σ a) →
    Function.Involutive σ → (σ b = b ∨ σ b = -b) →
    (∀ a c, tr (a * c) = tr (c * a)) → (∀ a, tr (σ a) = tr a) →
    (∀ a, (∀ c, tr (a * c) = 0) → a = 0) →
    IsEmbedding ρ → Function.Injective i →
    (∀ᶠ z in 𝓝 (1 : A), z ∈ Set.range ρ ↔ σ z * b * z = b) →
    (∀ v, v ∈ Set.range i ↔ σ v * b + b * v = 0) →
    (∀ g y, i (g • y) * ρ g = ρ g * i y) →
    let H := stabilizer G x
    ∀ [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
      (dh : Measure H) [dh.IsHaarMeasure], dh.IsMulRightInvariant

end Langlands.Endoscopy.Generic
