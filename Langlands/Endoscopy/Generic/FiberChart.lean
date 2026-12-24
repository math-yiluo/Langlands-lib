import Langlands.Endoscopy.Generic.TwistedChartTransfer
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialConjugacy

/-! # Measured regular orbits on an exponential descent chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange
  MulAction NormedSpace

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x a f

/-- A twisted fiber formula yields orbital descent on a common small exponential
chart, with the original tensor tests and prescribed twisted measures. -/
def FiberChartStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (u : SchwartzBruhat G)
    {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [ProperSpace F]
    {A : Type a} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    {X : Type x} [Zero X] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MulAction H X] [ContinuousSMul H X]
    (i : X → A) (ρ : H →* A) (e : OpenPartialHomeomorph X H),
    Continuous θ → Topology.IsClosedEmbedding ι → (∀ j, θ (ι j) = ι j) → δ ≠ 0 →
    TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u = 1 →
    Function.Injective ρ → Function.Injective i → Continuous i → i 0 = 0 →
    (∀ j v, i (j • v) = ρ j * i v * ρ j⁻¹) →
    0 ∈ e.source → e.target ⊆ V → (∀ v ∈ e.source, ρ (e v) = exp (i v)) →
    ∃ f : OpenPartialHomeomorph X H,
      0 ∈ f.source ∧ f.source ⊆ e.source ∧ (∀ v ∈ f.source, f v = e v) ∧
      (∀ ξ ∈ f.source, ∀ η ∈ f.source, ∀ y : G,
        y⁻¹ * ι (e ξ) * θ y = ι (e η) ↔ ∃ j : H, ι j = y ∧ j⁻¹ • ξ = η) ∧
      (∀ ξ ∈ f.source, IsClosed (orbit H ξ) →
        let m := e ξ
        let Z := twistedCentralizer θ.toMonoidHom (ι m)
        ∀ (μZ : Measure Z) (q : Measure (LeftQuotient Z)),
        IsCentralizerNormalized θ.toMonoidHom (ι m) μ μZ q →
        ∃ p : ChartOrbit ν f, p.m = m ∧ p.ξ = ξ ∧
          (∃ a : twistedCentralizer (MonoidHom.id H) p.m ≃ₜ* Z,
            (∀ j, (a j).val = ι j.val) ∧ MeasurePreserving a p.central μZ) ∧
          ∀ φ : SchwartzBruhat X, Function.support φ ⊆ f.source →
            twistedOrbitalIntegral θ.toMonoidHom (ι m) q (tensorLift e P u φ) =
              (δ : ℂ)⁻¹ * p.eval φ) ∧
      ∀ (y : G) (q : Measure (LeftQuotient (twistedCentralizer θ.toMonoidHom y))),
        (∀ ξ ∈ f.source, ¬IsTwistedConjugate ⊤ θ.toMonoidHom (ι (e ξ)) y) →
        ∀ φ : SchwartzBruhat X, Function.support φ ⊆ f.source →
          twistedOrbitalIntegral θ.toMonoidHom y q (tensorLift e P u φ) = 0

end Langlands.Endoscopy.Generic
