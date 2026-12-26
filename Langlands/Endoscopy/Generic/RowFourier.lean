import Langlands.Endoscopy.LieTrace.ColumnSpan
import Langlands.HarmonicAnalysis.Bicharacter.FourierRestriction

/-! # Simultaneous transfer from a common kernel on regular parameters -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Filter

universe y z i o

section
variable {Y : Type y} [TopologicalSpace Y] {Z : Type z} [TopologicalSpace Z]
    {I : Type i} {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (A : I → Distribution Y) (B : I → Distribution Z)

/-- Two Fourier expansions over the same regular parameters, with the same
kernel after rescaling the source transform. -/
def RowKernel (T : Module.End ℂ (SchwartzBruhat Y)) (U : Module.End ℂ (SchwartzBruhat Z))
    (γ : ℂ) (m : Measure Ω) (p : Ω → I) (k : I → Ω → ℂ) : Prop :=
  (∀ i w, ∀ᶠ v in 𝓝 w, k i v = k i w) ∧
  (∀ i f, Integrable (fun w => k i w * A (p w) f) m ∧
    γ * A i (T f) = ∫ w, k i w * A (p w) f ∂m) ∧
  ∀ i g, Integrable (fun w => k i w * B (p w) g) m ∧
    B i (U g) = ∫ w, k i w * B (p w) g ∂m

/-- Within one compact bound, the target has tests whose orbital integrals
localize around any parameter visible from a fixed compact source set. -/
def RowPatches (m : Measure Ω) (p : Ω → I) : Prop :=
  ∀ K : Set Y, IsCompact K → ∃ L : Set Z, IsCompact L ∧
    ∀ w : Ω, (∃ f ∈ SchwartzBruhat.supportedIn K, A (p w) f ≠ 0) →
    ∀ N ∈ 𝓝 w, ∃ g ∈ SchwartzBruhat.supportedIn L,
      (∀ v ∉ N, B (p v) g = 0) ∧ (∫ v, B (p v) g ∂m) ≠ 0

/-- Cover the rows meeting a compact source support by a family satisfying
Howe finiteness on the target, and isolate this family by a clopen cutoff. -/
def RowBounds [AddCommGroup Z] : Prop :=
  ∀ K : Set Y, IsCompact K → ∃ (s : Set I) (V : Set Z) (hV : IsClopen V),
    LieTrace.HoweFinite (fun i : s => B i) ∧
    (∀ i ∉ s, ∀ f ∈ SchwartzBruhat.supportedIn K, A i f = 0) ∧
    (∀ i ∈ s, ∀ g, B i (SchwartzBruhat.cutoff hV g) = B i g) ∧
    (∀ i ∉ s, ∀ g, B i (SchwartzBruhat.cutoff hV g) = 0)
end

/-- A single target test transfers all rows. On the Fourier side, one
linear combination of ordinary rows interpolates both finite test lists. -/
def RowFourierStatement : Prop :=
  ∀ {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [CompactOpenExhaustion Y]
    {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] [CompactOpenExhaustion Z]
    {I : Type i} (A : I → Distribution Y) (B : I → Distribution Z)
    (dY : Measure Y) [dY.IsAddHaarMeasure] {e : Y → Y → ℂ} (he : IsSelfDualBicharacter e)
    (dZ : Measure Z) [dZ.IsAddHaarMeasure] {e' : Z → Z → ℂ} (he' : IsSelfDualBicharacter e')
    (γ : ℂ) {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (m : Measure Ω) (p : Ω → I) (k : I → Ω → ℂ),
    let T := bicharacterFourierSB dY he
    let U := bicharacterFourierSB dZ he'
    γ ≠ 0 → RowKernel A B T U γ m p k → RowPatches A B m p → RowBounds A B →
    (∀ f, ∃ g, ∀ i, A i f = B i g) ∧
    ∀ (i : I) (P : Finset (SchwartzBruhat Y)) (Q : Finset (SchwartzBruhat Z)),
      ∃ S : Finset I, ∃ c : I → ℂ,
        (∀ f ∈ P, γ * A i (T f) = ∑ j ∈ S, c j * A j f) ∧
        (∀ g ∈ Q, B i (U g) = ∑ j ∈ S, c j * B j g)

end Langlands.Endoscopy.Generic
