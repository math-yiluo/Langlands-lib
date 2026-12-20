import Langlands.Endoscopy.Tempered.OrbitMatchingStatement
import Langlands.HarmonicAnalysis.UnitConjugation.FourierCosetTests

/-! # Tests for Lie algebra transfer on compact open cosets -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis ActionOrbital

universe g h y z r

/-- The translate of a compact open additive subgroup. -/
structure LatticeCoset (Y : Type y) [AddCommGroup Y] [TopologicalSpace Y] where
  center : Y
  L : AddSubgroup Y
  openL : IsOpen (L : Set Y)
  compactL : IsCompact (L : Set Y)

namespace OrbitRow
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [TopologicalSpace Y] [MulAction G Y] (A : OrbitRow μ Y)

/-- Sum with the specified weights and stabilizer quotient measures. -/
def sumOn (f : Y → ℂ) : ℂ :=
  ∑ i, (A.term i).weight * (letI := (A.term i).space
    orbitalIntegral G (A.term i).x (A.term i).ν f)

variable [AddCommGroup Y] [IsTopologicalAddGroup Y]

/-- Weighted quotient volumes of the part of each orbit in the coset. -/
def volume (a : LatticeCoset Y) : ℂ :=
  A.sumOn ((Homeomorph.addLeft a.center '' (a.L : Set Y)).indicator fun _ => 1)

/-- Weighted character integrals on the annihilator of the lattice, with
its original lattice volume as multiplier. -/
def gauss [MeasurableSpace Y] (dY : Measure Y) {e : Y → Y → ℂ}
    (he : IsSelfDualBicharacter e) (a : LatticeCoset Y) : ℂ :=
  A.sumOn ((he.annihilator (a.L : Set Y) : Set Y).indicator
    fun y => e y a.center * (dY.real a.L : ℂ))

end OrbitRow

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [MulAction G Y]
    {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [MulAction H Z]
    {R : Type r} (A : R → OrbitRow μ Y) (B : R → OrbitRow ν Z)

/-- For one source coset fix finitely many target cosets. Every finite
system of volume equations can be solved on these same target cosets. -/
def CosetVolumes : Prop :=
  ∀ a : LatticeCoset Y, ∃ k : ℕ, ∃ b : Fin k → LatticeCoset Z,
    ∀ S : Finset R, ∃ c : Fin k → ℂ, ∀ q ∈ S,
      (A q).volume a = ∑ i, c i * (B q).volume (b i)

/-- On any two finite lists of cosets the character integrals for a given
row are obtained from volume rows by the same linear combination. -/
def CosetIntegrals [MeasurableSpace Y] [MeasurableSpace Z]
    (dY : Measure Y) {e : Y → Y → ℂ} (he : IsSelfDualBicharacter e)
    (dZ : Measure Z) {e' : Z → Z → ℂ} (he' : IsSelfDualBicharacter e') (γ : ℂ) : Prop :=
  ∀ (q : R) (U : Finset (LatticeCoset Y)) (V : Finset (LatticeCoset Z)),
    ∃ S : Finset R, ∃ c : R → ℂ,
      (∀ a ∈ U, γ * (A q).gauss dY he a = ∑ i ∈ S, c i * (A i).volume a) ∧
      (∀ b ∈ V, (B q).gauss dZ he' b = ∑ i ∈ S, c i * (B i).volume b)

end

/-- Finite tests for existence of matching Schwartz–Bruhat functions and
compatibility of matching with Fourier transformation. -/
def CosetTransferStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [CompactOpenExhaustion Y] [MulAction G Y] [MeasurableSpace Y] [BorelSpace Y]
    {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [CompactOpenExhaustion Z] [MulAction H Z] [MeasurableSpace Z] [BorelSpace Z]
    {R : Type r} (A : R → OrbitRow μ Y) (B : R → OrbitRow ν Z)
    (dY : Measure Y) [dY.IsAddHaarMeasure] {e : Y → Y → ℂ} (he : IsSelfDualBicharacter e)
    (dZ : Measure Z) [dZ.IsAddHaarMeasure] {e' : Z → Z → ℂ} (he' : IsSelfDualBicharacter e')
    (γ : ℂ), CosetVolumes A B → CosetIntegrals A B dY he dZ he' γ →
    (∀ φ, ∃ ψ, LieMatches A B φ ψ) ∧
    ∀ φ ψ, LieMatches A B φ ψ →
      LieMatches A B (γ • bicharacterFourierSB dY he φ) (bicharacterFourierSB dZ he' ψ)

end Langlands.Endoscopy.Tempered
