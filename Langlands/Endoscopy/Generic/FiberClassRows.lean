import Langlands.Endoscopy.Generic.FiberChart
import Langlands.Endoscopy.Generic.SkewOrbitClosed
import Langlands.Endoscopy.Tempered.OrbitMatchingStatement

/-! # Local norm classes and twisted Lie orbital rows -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange
  MulAction NormedSpace Filter _root_.Polynomial
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x a f b r

/-- On a common small chart the indices of the measured row correspond exactly
to the twisted classes meeting the chart, for any system of representatives. -/
def FiberClassRowsStatement : Prop :=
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
    (σ : A → A) (i : X → A) (ρ : H →* Aˣ) (e : OpenPartialHomeomorph X H),
    Continuous θ → Topology.IsClosedEmbedding ι → (∀ j, θ (ι j) = ι j) → δ ≠ 0 →
    TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u = 1 →
    Continuous σ → σ 1 = 1 → Function.Involutive σ → (∀ a b, σ (a * b) = σ b * σ a) →
    (∀ᶠ g in 𝓝 (1 : Aˣ), σ g.val = (g⁻¹).val → g ∈ Set.range ρ) →
    Function.Injective ρ → Function.Injective i → Continuous i → i 0 = 0 →
    (∀ v, σ (i v) = -i v) → (∀ j v, i (j • v) = (ρ j).val * i v * ((ρ j)⁻¹).val) →
    0 ∈ e.source → e.target ⊆ V → (∀ v ∈ e.source, (ρ (e v)).val = exp (i v)) →
    ∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧ U ⊆ e.source ∧
      ∀ {I : Type b} (T : TwistedTransferDatum.{g,b,r} G θ.toMonoidHom I),
      ∀ (N : I → G → Prop), T.IsNormalized μ → IsClassSystem θ.toMonoidHom N T.rep →
      ∀ (γ : I) (c : ℂ), (∀ v ∈ U, N γ (ι (e v)) →
        ∃ p : _root_.Polynomial F, p.Separable ∧ aeval (i v) p = 0) →
      ∃ (R : OrbitRow ν X) (idx : Fin R.count ↪ T.Rep γ),
        (∀ j, j ∈ Set.range idx ↔ ∃ v ∈ U,
          IsTwistedConjugate ⊤ θ.toMonoidHom (T.rep γ j) (ι (e v))) ∧
        (∀ v ∈ U, N γ (ι (e v)) ↔ ∃! n, v ∈ orbit H (R.term n).x) ∧
        (∀ n, (R.term n).x ∈ U ∧
          IsTwistedConjugate ⊤ θ.toMonoidHom (T.rep γ (idx n)) (ι (e (R.term n).x)) ∧
          (R.term n).weight = c * T.factor γ (T.rep γ (idx n)) / (δ : ℂ) ∧
          ∀ φ : SchwartzBruhat X, Function.support φ ⊆ U →
            let y := T.rep γ (idx n)
            twistedOrbitalIntegral θ.toMonoidHom y (T.quotientMeasure y) (tensorLift e P u φ) =
              (δ : ℂ)⁻¹ * (R.term n).integral φ) ∧
        ∀ φ : SchwartzBruhat X, Function.support φ ⊆ U →
          R.value φ = c * ∑ j, T.factor γ (T.rep γ j) *
            twistedOrbitalIntegral θ.toMonoidHom (T.rep γ j) (T.quotientMeasure (T.rep γ j))
              (tensorLift e P u φ)

end Langlands.Endoscopy.Generic
