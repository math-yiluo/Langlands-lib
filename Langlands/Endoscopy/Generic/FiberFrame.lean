import Langlands.Endoscopy.Generic.TwistedChartTransfer
import Langlands.Endoscopy.Tempered.FrameMassStatement
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialConjugacy

/-! # Frame masses of dilated terms from twisted centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange
  MulAction NormedSpace HarmonicAnalysis.UnitConjugation

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x a f b
open scoped _root_.Topology

/-- A fixed exponential neighborhood works for all dilations and twisted
conjugators. The centralizer measure of the original representative determines
the stabilizer mass of the resulting Lie term in every frame. -/
def FiberFrameStatement : Prop :=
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
    {X : Type x} [AddCommGroup X] [Module F X] [TopologicalSpace X] [ContinuousConstSMul F X]
    [T2Space X] [LocallyCompactSpace X]
    [MulAction H X] [ContinuousSMul H X] [SMulCommClass H F X]
    (i : X → A) (ρ : H →* A) (e : OpenPartialHomeomorph X H),
    Continuous θ → Topology.IsClosedEmbedding ι → (∀ j, θ (ι j) = ι j) → δ ≠ 0 →
    TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u = 1 →
    Function.Injective ρ → Function.Injective i → Continuous i → i 0 = 0 →
    (∀ j v, i (j • v) = ρ j * i v * ρ j⁻¹) →
    0 ∈ e.source → e.target ⊆ V → (∀ v ∈ e.source, ρ (e v) = exp (i v)) →
    ∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧ U ⊆ e.source ∧
      (∀ (x : X) (t : Fˣ) (y j : G) (w : ℂ)
        (m : Measure (twistedCentralizer θ.toMonoidHom y))
        (q : Measure (LeftQuotient (twistedCentralizer θ.toMonoidHom y))),
        t • x ∈ U → IsClosed (orbit H (t • x)) → j⁻¹ * y * θ j = ι (e (t • x)) →
        IsCentralizerNormalized θ.toMonoidHom y μ m q →
        ∃ R : OrbitTerm ν X, R.x = x ∧ R.weight = w ∧
          (∀ φ : SchwartzBruhat X, Function.support (scalarDilation t φ) ⊆ U →
            twistedOrbitalIntegral θ.toMonoidHom y q (tensorLift e P u (scalarDilation t φ)) =
              (δ : ℂ)⁻¹ * R.integral φ) ∧
          ∀ {B : Type b} [Zero B] [TopologicalSpace B] [MeasurableSpace B]
            (C : B → X) (db : Measure B) (r : ℂ),
            R.FrameMass e C db r ↔ ∃ W ∈ 𝓝 (0 : B), ∀ S ⊆ W, IsOpen S → IsCompact S →
              (m.real {z | j⁻¹ * z.val * j ∈ ι '' ((e ∘ C) '' S)} : ℂ) = r * (db.real S : ℂ)) ∧
      ∀ (y : G) (q : Measure (LeftQuotient (twistedCentralizer θ.toMonoidHom y))),
        (∀ x ∈ U, ¬IsTwistedConjugate ⊤ θ.toMonoidHom (ι (e x)) y) →
        ∀ φ : SchwartzBruhat X, Function.support φ ⊆ U →
          twistedOrbitalIntegral θ.toMonoidHom y q (tensorLift e P u φ) = 0

end Langlands.Endoscopy.Generic
