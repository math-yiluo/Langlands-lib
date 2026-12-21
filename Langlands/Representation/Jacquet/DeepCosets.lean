import Langlands.Representation.Jacquet.DeepTranslate

/-! # Coset expansion of compactly averaged central translates -/

noncomputable section
namespace Langlands.Jacquet.DeepLevel
open HarmonicAnalysis MeasureTheory Hecke
universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [T2Space H]
    [NonarchimedeanGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {ι : H →* G} {N : Subgroup G} {δ : H →* ℂ}
    {a : Subgroup.center H} {f : SchwartzBruhat H} (L : DeepLevel ι N δ a f)

/-- The pushforward under `k ↦ k * x` of the mass-one indicator on `K`. -/
def coset (μ : Measure G) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (x : G) : SchwartzBruhat G :=
  haarScale x • TestFunction.rightTranslate x⁻¹
    (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK))

/-- The level in the Levi coordinates. -/
def preimage : OpenSubgroup H := OpenSubgroup.comap ι L.continuous L.K

/-- One term of the lifted test, with the Jacquet weight. -/
def imageCoset (μ : Measure G) (n : ℕ) (h : H) : SchwartzBruhat G :=
  δ (a.val ^ n * h) • coset μ L.K L.compact (ι (a.val ^ n * h))

/-- One finite expansion suffices both before lifting and for all central powers. -/
def DeepCosetsStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [T2Space H]
    [NonarchimedeanGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    {ι : H →* G} {N : Subgroup G} {δ : H →* ℂ}
    {a : Subgroup.center H} {f : SchwartzBruhat H} (L : DeepLevel ι N δ a f)
    (hc : IsCompact (L.preimage : Set H)),
    ∃ (S : Finset H) (c : H → ℂ), (∀ h ∈ S, f h ≠ 0) ∧
      f = ∑ h ∈ S, c h • coset ν L.preimage hc h ∧
      ∀ n : ℕ, L.lift μ ν n = ∑ h ∈ S, c h • L.imageCoset μ n h

end Langlands.Jacquet.DeepLevel
