import Langlands.Endoscopy.Tempered.LeviProductTransferStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory MeasureTheory.Measure TraceFormula QuotientIntegration HarmonicAnalysis Topology

universe m g i j

attribute [local instance high] quotientMeasurable
attribute [local instance] quotientBorel

/-- Compare a twisted orbital integral before and after passing to an
open subgroup, retaining the component index of the twisted centralizer. -/
def ComponentOrbitalStatement : Prop :=
  ∀ {L : Type m} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [T2Space L] [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (e : L →* G) (μ : Measure L) (ν : Measure G)
    [ν.IsHaarMeasure] [IsMulRightInvariant ν],
    IsClosedEmbedding e → μ = ν.comap e →
    ∀ {I : Type i} [Fintype I] (a : I → G), (∀ y, ∃! i, ∃ x, e x * a i = y) →
    ∀ (σ : L →* L) (θ : G →* G), Continuous θ → (∀ l, θ (e l) = e (σ l)) →
    ∀ (δ : L) (P : LeviOrbitMeasure μ σ δ) (Q : LeviOrbitMeasure ν θ (e δ)),
    IsMulLeftInvariant Q.center →
    ∀ (c : twistedCentralizer σ δ →* twistedCentralizer θ (e δ)),
      (∀ x, (c x : G) = e x) → P.center = Q.center.comap c →
    ∀ {J : Type j} [Fintype J] (b : J → twistedCentralizer θ (e δ)),
      (∀ y, ∃! j, ∃ x, b j * c x = y) →
      IsClosedEmbedding (twistedOrbitFunction θ (e δ) id) →
    ∀ (f : SchwartzBruhat G),
      (Fintype.card J : ℂ) * twistedOrbitalIntegral θ (e δ) Q.quotient f =
        ∑ i, twistedOrbitalIntegral σ δ P.quotient (fun x => f (twistedConj θ (a i) (e x)))

end Langlands.Endoscopy.Tempered
