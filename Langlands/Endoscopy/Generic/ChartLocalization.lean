import Langlands.Endoscopy.Tempered.GermDilationStatement
import Langlands.HarmonicAnalysis.Distribution.TopologicalSupport

/-! # Localizing a transfer to an open chart by conjugation -/

namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Tempered
universe h y i

/-- An arbitrary family of invariant evaluations on a test can be realized
simultaneously inside the chart when the active rows lie in a clopen region
covered by conjugates of the chosen open set. -/
def ChartLocalizationStatement : Prop :=
  ∀ {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] (e : OpenPartialHomeomorph Y H)
    (V W : Set H) {I : Type i} (Z : I → Distribution H),
    IsOpen V → V ⊆ e.target → IsClopen W → (∀ x ∈ W, ∃ a : H, a * x * a⁻¹ ∈ V) →
    (∀ i, (Z i).IsConjugationInvariant) →
    (∀ i, (Z i).support ⊆ W ∨ (Z i).support ⊆ Wᶜ) →
    ∀ f : SchwartzBruhat H, (∀ i, (Z i).support ⊆ Wᶜ → Z i f = 0) →
    ∃ (y : SchwartzBruhat Y) (b : SchwartzBruhat H), InChart e y b ∧
      Function.support b ⊆ V ∧ ∀ i, Z i b = Z i f

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.ChartLocalizationStatement
