import Langlands.Endoscopy.Tempered.LeviNaturalityStatement
import Langlands.Endoscopy.Tempered.CosetRestrictionStatement
import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.BaseChange.TwistedLocalGroupTransport

/-! # Descent of a family of paired extensions to a connected Levi -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange

universe m h v x b j k

/-- A natural family on the full Levi induces one family on the connected
labels, compatible with all embeddings. The zero-extended trace identity is
asserted separately for each full representation, retaining every occurrence. -/
def LeviOccurrenceDescentStatement : Prop :=
  ∀ {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    (H : Subgroup M) (hH : IsOpen (H : Set M)) [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {L : Type h} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [LocallyCompactSpace L] [TotallyDisconnectedSpace L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [ν.IsHaarMeasure] (α : L ≃ₜ* H) (θ : M ≃* M) (w : L ≃ₜ* L),
    ν.map α = μ.comap ((↑) : H → M) →
    (∀ l, θ (α l : M) = (α (w l) : M)) →
    ∀ {B : Type b} {W : B → Type v} [∀ c, AddCommGroup (W c)] [∀ c, Module ℂ (W c)]
      (τ : ∀ c, Representation ℂ M (W c)) (ha : ∀ c, IsAdmissible (τ c))
      (A : ∀ c, Extension θ (τ c)), NaturalOn H τ A →
    let R : ∀ c, Representation ℂ L (W c) :=
      fun c => ((τ c).comp H.subtype).comp α.toMonoidHom
    ∀ (S : ∀ c, Splitting.{h,v,v,k} (R c)) {J : Type j} {V : J → Type x}
      [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (π : ∀ d, Representation ℂ L (V d)) (hπ : ∀ d, IsAdmissible (π d))
      (tag : ∀ c, (S c).I → J),
      (∀ d, ∃ c i, tag c i = d) →
      (∀ c i, Nonempty (((S c).rep i).Equiv (π (tag c i)))) →
    ∃ C : ∀ d, Representation.Equiv ((π d).comp w.symm.toMonoidHom) (π d),
      (∀ d c (p : (π d).IntertwiningMap (R c)) x, p (C d x) = A c (p x)) ∧
      ∀ c f, twistedDistribution μ (τ c) (ha c) (A c).toLinearMap
        (cosetTest H hH 1 (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) =
          ∑ i : (S c).I, twistedDistribution ν (π (tag c i)) (hπ (tag c i))
            (C (tag c i)).toLinearMap f

end Langlands.Endoscopy.Tempered
