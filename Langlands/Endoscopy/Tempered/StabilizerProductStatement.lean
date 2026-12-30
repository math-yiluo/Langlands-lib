import Langlands.Endoscopy.Tempered.ChartClassesStatement
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPiStatement

/-! # Comparison of stabilizer masses in product coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation MulAction Filter
open scoped _root_.Topology

universe g l r

set_option maxHeartbeats 2000000 in
/-- The ratio of compact-normalized group measure to self-dual additive
measure is multiplicative under compatible local product coordinates. -/
def StabilizerProductStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : Type l} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [LocallyCompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    {R : Type r} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    {μ : Measure G} {ν : Measure L} {ρ : Measure R}
    {X Y Z : Type} [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction L Y] [TopologicalSpace Z] [MulAction R Z]
    (x : OrbitTerm μ X) (y : OrbitTerm ν Y) (z : OrbitTerm ρ Z),
    x.UnitVolume → y.UnitVolume → z.UnitVolume →
    IsClosed (stabilizer G x.x : Set G) → IsClosed (stabilizer L y.x : Set L) →
    IsClosed (stabilizer R z.x : Set R) →
    ∀ {B B₁ B₂ : Type}
      [AddCommGroup B] [Module F B] [FiniteDimensional F B] [TopologicalSpace B]
      [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]
      [AddCommGroup B₁] [Module F B₁] [FiniteDimensional F B₁] [TopologicalSpace B₁]
      [IsModuleTopology F B₁] [MeasurableSpace B₁] [BorelSpace B₁]
      [AddCommGroup B₂] [Module F B₂] [FiniteDimensional F B₂] [TopologicalSpace B₂]
      [IsModuleTopology F B₂] [MeasurableSpace B₂] [BorelSpace B₂]
      (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F B)
      (β₁ : LinearMap.BilinForm F B₁) (β₂ : LinearMap.BilinForm F B₂),
    β.IsSymm → β₁.IsSymm → β₂.IsSymm →
    β.Nondegenerate → β₁.Nondegenerate → β₂.Nondegenerate →
    ∀ (e : X → G) (e₁ : Y → L) (e₂ : Z → R) (C : B → X) (C₁ : B₁ → Y) (C₂ : B₂ → Z)
      (m b₁ b₂ : ℂ),
    x.FrameMass e C (pairingSelfDualMeasure ψ β) m →
    y.FrameMass e₁ C₁ (pairingSelfDualMeasure ψ β₁) b₁ →
    z.FrameMass e₂ C₂ (pairingSelfDualMeasure ψ β₂) b₂ →
    ∀ (a : stabilizer G x.x ≃ₜ* (stabilizer L y.x × stabilizer R z.x))
      (f : B ≃L[F] (B₁ × B₂)),
    (∀ u v, prodBilinForm β₁ β₂ (f u) (f v) = β u v) →
    (∀ᶠ u in 𝓝 (0 : B), ∃ h : stabilizer G x.x, (h : G) = e (C u) ∧
      ((a h).1 : L) = e₁ (C₁ (f u).1) ∧ ((a h).2 : R) = e₂ (C₂ (f u).2)) →
    m = b₁ * b₂

end Langlands.Endoscopy.Tempered
