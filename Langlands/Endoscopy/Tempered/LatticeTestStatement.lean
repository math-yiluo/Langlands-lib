import Langlands.HarmonicAnalysis.Bicharacter.Fourier
import Langlands.HarmonicAnalysis.Distribution.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Lattice tests for ordinary Whittaker coefficients -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis

universe g y r

/-- On the chart of `L`, conjugation changes the two functions by the same
finite character at each point. Agreement is required on the locus where
the character is trivial. The conjugating representatives need not form a group. -/
def CommonPhase {G : Type g} [Group G] [TopologicalSpace G]
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y G) (L : AddSubgroup Y)
    (f : SchwartzBruhat G) (w : Y → ℂ) : Prop :=
  Function.support f ⊆ e '' (L : Set Y) ∧
    ∃ (R : Type r) (_ : Group R) (_ : Fintype R) (a : R → G),
    (∀ i x, a i * x * (a i)⁻¹ ∈ e '' (L : Set Y) → x ∈ e '' (L : Set Y)) ∧
    ∀ x ∈ L, ∃ χ : R →* ℂˣ,
      (χ = 1 → f (e x) = w x) ∧
      ∀ i, ∃ u ∈ L, e u = a i * e x * (a i)⁻¹ ∧
        f (e u) = (χ i : ℂ) * f (e x) ∧ w u = (χ i : ℂ) * w x

/-- The translate of the annihilator of the test lattice. -/
def dualCell {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    {B : Y → Y → ℂ} (hB : IsSelfDualBicharacter B) (L : AddSubgroup Y) (z : Y) : Set Y :=
  {x | x - z ∈ hB.annihilator (L : Set Y)}

/-- The compact test can be replaced against every invariant distribution
by the transport of a test whose Fourier transform is a single dual coset. -/
def LatticeTestStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] (dY : Measure Y) [dY.IsAddHaarMeasure]
    {B : Y → Y → ℂ} (hB : IsSelfDualBicharacter B)
    (e : OpenPartialHomeomorph Y G) (L : AddSubgroup Y) (z : Y) (f : SchwartzBruhat G),
    IsOpen (L : Set Y) → IsCompact (L : Set Y) → (L : Set Y) ⊆ e.source →
    CommonPhase.{g,y,r} e L f (fun x => (dY.real (L : Set Y) : ℂ)⁻¹ * B (-z) x) →
    ∃ (φ : SchwartzBruhat Y) (b : SchwartzBruhat G),
      Function.support φ ⊆ (L : Set Y) ∧ Function.support b ⊆ e '' (L : Set Y) ∧
      (∀ x ∈ e.source, b (e x) = φ x) ∧
      (∀ x, bicharacterFourierSB dY hB φ x = (dualCell hB L z).indicator (fun _ => 1) x) ∧
      ∀ D : Distribution G, D.IsConjugationInvariant → D f = D b

end Langlands.Endoscopy.Tempered
