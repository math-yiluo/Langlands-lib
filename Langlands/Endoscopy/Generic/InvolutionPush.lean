import Langlands.Endoscopy.Generic.InvolutionDescent
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Langlands.Endoscopy.Tempered.OrbitCellStatement

/-! # Twisted pushforward and local normalization in split exponential charts -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace HarmonicAnalysis MeasureTheory Filter Tempered _root_.Topology
open scoped NNReal
universe g h

/-- Twisted descent in exponential coordinates for the two eigenspaces of
an anti-involution, with the Haar and test normalizations for compact tests. -/
def InvolutionPushStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M]
    [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [MeasurableSpace T] [BorelSpace T]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (θ : MulAut G) (ι : H →* G) (ρ : G →* A) (i : (M × T) ≃L[F] A) (σ : A →L[F] A),
    let δ := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ) ^ Module.finrank F M
    IsOpenEmbedding ρ → IsEmbedding ι → (∀ g, θ g = g ↔ ∃ j, ι j = g) →
    σ 1 = 1 → (∀ x y, σ (x * y) = σ y * σ x) → (∀ g, σ (ρ g) = ρ ((θ g)⁻¹)) →
    (∀ y, σ (i y) = -i (-y.1,y.2)) →
    Continuous θ ∧ Function.Involutive θ ∧
    ∃ (V : Set H) (e : OpenPartialHomeomorph (M × T) G) (f : OpenPartialHomeomorph T H),
      IsClopen V ∧ 1 ∈ V ∧ (∀ j m : H, j * m * j⁻¹ ∈ V ↔ m ∈ V) ∧
      0 ∈ e.source ∧ e 0 = 1 ∧
      (∀ y ∈ e.source, ρ (e y) = exp (i y) ∧ (-y.1,y.2) ∈ e.source ∧ θ (e y) = e (-y.1,y.2)) ∧
      (∀ g : G, ∀ y ∈ e.source, ∀ w ∈ e.source,
        i w = ρ g * i y * ρ g⁻¹ → e w = g * e y * g⁻¹) ∧
      0 ∈ f.source ∧ f 0 = 1 ∧ f.target ⊆ V ∧
      (∀ v ∈ f.source, (0,v) ∈ e.source ∧ ι (f v) = e (0,v)) ∧
      ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
        (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
        (dT : Measure T) [dT.IsAddHaarMeasure] (Z : AddSubgroup T),
        IsOpen (Z : Set T) → IsCompact (Z : Set T) →
        ∃ (c : ℝ≥0) (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
          (u : SchwartzBruhat G), 0 < c ∧ (c • ν).IsHaarMeasure ∧ (c • ν).IsMulRightInvariant ∧
          IsTwistedPush μ (c • ν) θ ι V P ∧ TwistedFibers (c • ν) θ ι V δ P ∧
          Distribution.ofMeasure μ u = 1 ∧
          ∀ t : ℕ → Fˣ, Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
            ∀ᶠ n in atTop, (c • ν).real (f '' (scaledSubgroup Z (t n) : Set T)) =
              dT.real (scaledSubgroup Z (t n) : Set T)

end Langlands.Endoscopy.Generic
