import Langlands.Endoscopy.Generic.IsometryModulus

/-! # Relative Haar modulus from a cyclic trace -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.Generic
universe g

/-- For a symmetric or alternating isometry group the nondegenerate trace
pairing on the ambient algebra gives the modulus exponent as the rank
of the commutator map on the skew space. -/
def TraceModulusStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {V : Type} [NormedAddCommGroup V] [NormedSpace F V] [IsUltrametricDist V]
    [FiniteDimensional F V]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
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
    (∀ t : Fˣ, ∃ u : G, u • x = t ^ 2 • x) →
    OrbitModulus F G x (Module.finrank F (LinearMap.range
      ((LinearMap.mulLeft F (i x) - LinearMap.mulRight F (i x)).comp i)))

end Langlands.Endoscopy.Generic
