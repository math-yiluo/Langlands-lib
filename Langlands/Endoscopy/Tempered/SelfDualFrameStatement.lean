import Langlands.Endoscopy.Tempered.StabilizerFrameStatement
import Langlands.Endoscopy.Tempered.RowDiscriminantMassStatement

/-! # Intrinsic self-dual centralizer masses -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open NormedSpace MeasureTheory Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

universe f g y b v

/-- Measure the stabilizer in the exponential chart on the Lie centralizer itself. -/
def OrbitTerm.SelfDualMass {F : Type f} [NontriviallyNormedField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [MeasurableSpace Y] [MulAction G Y]
    (T : OrbitTerm μ Y) (ψ : UnitaryAdditiveCharacter F) (β : BilinForm F Y)
    (e : Y → G) (d : Y →ₗ[F] Y) (v : ℂ) : Prop :=
  let K := LinearMap.ker d
  T.FrameMass e K.subtype (pairingSelfDualMeasure ψ (β.comp K.subtype K.subtype)) v

/-- A nonsingular quotient discriminant gives a positive mass with respect to
self-dual measure. Its value is independent of the frame for the centralizer. -/
def SelfDualFrameStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsUltrametricDist Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    {R : Type v} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
    (T : OrbitTerm μ Y) (i : Y →L[F] R) (ρ : G →* R) (e : OpenPartialHomeomorph Y G)
    (ψ : UnitaryAdditiveCharacter F) (β : BilinForm F Y) (d : Y →ₗ[F] Y),
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, ρ (e z) = exp (i z)) →
    (∀ g : G, i (g • T.x) = ρ g * i T.x * ρ g⁻¹) →
    (∀ z, i (d z) = i T.x * i z - i z * i T.x) →
    β.IsSymm → β.Nondegenerate → (∀ z y, β z (d y) = -β (d z) y) → detModuloKernel d ≠ 0 →
    (∃ a : ℝ, 0 < a ∧ T.SelfDualMass ψ β e d (a : ℂ)) ∧
    ∀ {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
      [MeasurableSpace B] [BorelSpace B] (C : B →ₗ[F] Y) (a : ℂ),
      Function.Injective C → C.range = LinearMap.ker d →
      (T.SelfDualMass ψ β e d a ↔ T.FrameMass e C (pairingSelfDualMeasure ψ (β.comp C C)) a)

end Langlands.Endoscopy.Tempered
