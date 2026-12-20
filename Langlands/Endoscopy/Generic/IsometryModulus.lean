import Langlands.Endoscopy.Generic.IsometryChart

/-! # Relative Haar modulus for isometry groups -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.Generic
universe g

/-- For the adjoint action of an isometry group, the radical criterion
for the relative modulus only needs the infinitesimal centralizer,
the invariant alternating form and square conjugators. -/
def IsometryModulusStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {V : Type} [NormedAddCommGroup V] [NormedSpace F V] [IsUltrametricDist V]
    [FiniteDimensional F V]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [DistribMulAction G V] [SMulCommClass G F V]
    (b : A) (σ : A →+ A) (ρ : G →* A) (i : V →ₗ[F] A)
    (ω : V →ₗ[F] LinearMap.BilinForm F V) (x : V),
    IsUnit b → σ 1 = 1 → (∀ a c, σ (a * c) = σ c * σ a) →
    IsEmbedding ρ → Function.Injective i →
    (∀ᶠ z in 𝓝 (1 : A), z ∈ Set.range ρ ↔ σ z * b * z = b) →
    (∀ v, v ∈ Set.range i ↔ σ v * b + b * v = 0) →
    (∀ g y, i (g • y) * ρ g = ρ g * i y) →
    (ω x).IsAlt → (∀ (u : G) a c d, ω (u • a) (u • c) (u • d) = ω a c d) →
    (∀ y, y ∈ LinearMap.ker (ω x) ↔ i y * i x = i x * i y) →
    (∀ t : Fˣ, ∃ u : G, u • x = t ^ 2 • x) →
    OrbitModulus F G x (Module.finrank F (V ⧸ LinearMap.ker (ω x)))

end Langlands.Endoscopy.Generic
