import Langlands.Representation.Character.Basic
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Langlands.Representation.Mirabolic.MixedProducts

/-! # Character evaluations on a product endoscopic group -/

namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory
universe g h v w

/-- A finite tensor expansion of a product test computes every external
character simultaneously, using the product Haar measure. -/
def ExternalTraceStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure]
    (f : SchwartzBruhat (G × H)) {n : ℕ} (u : Fin n → SchwartzBruhat G)
    (b : Fin n → SchwartzBruhat H),
    (∀ y : G × H, f y = ∑ k, u k y.1 * b k y.2) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
      {W : Type w} [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
      (hρ : IsAdmissible ρ) (hσ : IsAdmissible σ)
      (h : IsAdmissible (MixedProductTensor.external ρ σ)),
      Character.distribution (μ.prod ν) (MixedProductTensor.external ρ σ) h f =
        ∑ k, Character.distribution μ ρ hρ (u k) * Character.distribution ν σ hσ (b k)

end Langlands.Endoscopy.Generic
