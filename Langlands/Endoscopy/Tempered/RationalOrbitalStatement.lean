import Langlands.Endoscopy.Tempered.LeviProductTransferStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory MeasureTheory.Measure TraceFormula QuotientIntegration HarmonicAnalysis Topology

universe m g i j

attribute [local instance high] quotientMeasurable
attribute [local instance] quotientBorel

/-- Rational representatives in one full orbit, with compatible measures. -/
structure RationalOrbitData {L : Type m} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (e : L →* G)
    {μ : Measure L} {ν : Measure G} {σ : L →* L} {θ : G →* G}
    {δ : G} (Q : LeviOrbitMeasure ν θ δ) {I : Type i} (p : I → L)
    (P : ∀ i, LeviOrbitMeasure μ σ (p i)) where
  left : IsMulLeftInvariant Q.center
  orbit : IsClosedEmbedding (twistedOrbitFunction θ δ id)
  a : I → G
  point : ∀ i, twistedConj θ (a i) δ = e (p i)
  classes : ∀ y, ∃! i, ∃ x, twistedConj θ y δ = e (twistedConj σ x (p i))
  c : ∀ i, twistedCentralizer σ (p i) →* twistedCentralizer θ δ
  conj : ∀ i x, (c i x : G) = a i * e x * (a i)⁻¹
  center : ∀ i, (P i).center = Q.center.comap (c i)
  J : I → Type j
  [fin : ∀ i, Fintype (J i)]
  b : ∀ i, J i → twistedCentralizer θ δ
  cosets : ∀ i y, ∃! j, ∃ x, b i j * c i x = y

/-- Decompose a full twisted orbit using one small representative per rational
class, transporting the centralizer measures through the chosen conjugators. -/
def RationalOrbitalStatement : Prop :=
  ∀ {L : Type m} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [T2Space L] [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (e : L →* G) (μ : Measure L) (ν : Measure G) [ν.IsHaarMeasure],
    IsClosedEmbedding e → μ = ν.comap e →
    ∀ (σ : L →* L) (θ : G →* G), Continuous σ → Continuous θ →
      (∀ l, θ (e l) = e (σ l)) →
    ∀ (δ : G) (Q : LeviOrbitMeasure ν θ δ) {I : Type i} [Fintype I]
      (p : I → L) (P : ∀ i, LeviOrbitMeasure μ σ (p i)),
      RationalOrbitData.{m,g,i,j} e Q p P →
    ∀ (f : SchwartzBruhat G),
      twistedOrbitalIntegral θ δ Q.quotient f =
        ∑ i, twistedOrbitalIntegral σ (p i) (P i).quotient (⇑f ∘ e)

end Langlands.Endoscopy.Tempered
