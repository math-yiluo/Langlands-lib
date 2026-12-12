import Langlands.Representation.Character.Basic
import Mathlib.RepresentationTheory.Irreducible

/-! # Multiplicity one from an identity of product characters -/

noncomputable section

namespace Langlands.Character

open MeasureTheory HarmonicAnalysis

universe uP uG uW uI

/-- A convergent sum of product characters equal to a single irreducible product character
has exactly one term, with equivalent local factors. -/
def ProductTraceMultiplicityOneStatement : Prop :=
  ∀ (P : Type uP) [Fintype P] (G : P → Type uG) [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (W : P → Type uW) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (σ : ∀ v, Representation ℂ (G v) (W v)) (hσ : ∀ v, IsAdmissible (σ v))
    (ι : Type uI) (U : ι → P → Type uW) [∀ i v, AddCommGroup (U i v)]
    [∀ i v, Module ℂ (U i v)] (π : ∀ i v, Representation ℂ (G v) (U i v))
    (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ v, (σ v).IsIrreducible) → (∀ i v, (π i v).IsIrreducible) →
    (∀ f : ∀ v, SchwartzBruhat (G v),
      HasSum (fun i => ∏ v, distribution (μ v) (π i v) (hπ i v) (f v))
        (∏ v, distribution (μ v) (σ v) (hσ v) (f v))) →
    ∃ i : ι, (∀ j, j = i) ∧ ∀ v, Nonempty ((π i v).Equiv (σ v))

end Langlands.Character

