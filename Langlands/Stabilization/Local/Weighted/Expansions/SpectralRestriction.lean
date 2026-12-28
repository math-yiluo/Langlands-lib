import Langlands.Stabilization.Local.Weighted.Expansions.SpectralFibre

/-! # The restriction map on spectral distributions -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open BaseChange MeasureTheory HarmonicAnalysis

universe u v

/-- Ordinary irreducible distribution characters with the specified Haar measure. -/
def ambientCharacters {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (dh : Measure H) [dh.IsHaarMeasure] : Set (Distribution H) :=
  {δ | ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ H V)
    (h : IsAdmissible ρ), ρ.IsIrreducible ∧ δ = Character.distribution dh ρ h}

/-- The span of the twisted characters for irreducible underlying action. -/
def twistedSpectrum {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure] (θ : G ≃* G) :
    Submodule ℂ (Distribution G) :=
  Submodule.span ℂ {δ : Distribution G |
    ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module ℂ V) (π : Representation ℂ G V)
      (h : IsAdmissible π) (U : (Module.End ℂ V)ˣ), π.IsIrreducible ∧
      (∀ g, U * π.asGroupHom g = π.asGroupHom (θ g) * U) ∧
      δ = twistedDistribution dg π h U.val}

/-- MW III.2.4(2) on integrated distribution characters in fixed Haar coordinates. -/
def SpectralRestrictionStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [SigmaCompactSpace G] [SigmaCompactSpace H]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists →
    Finite (D ⧸ (Subgroup.center H).map A.q) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dh : Measure H) [dh.IsHaarMeasure],
    ∃! L : Submodule.span ℂ (ambientCharacters.{u,v} dh) →ₗ[ℂ] Distribution G,
      LinearMap.range L = twistedSpectrum.{u,v} dg θ ∧
      ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
        (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible),
        ∃ hr : IsAdmissible (ρ.comp A.i),
          L ⟨Character.distribution dh ρ ha, Submodule.subset_span
            (show Character.distribution dh ρ ha ∈ ambientCharacters.{u,v} dh from
              ⟨V, _, _, ρ, ha, hi, rfl⟩)⟩ = twistedDistribution dg (ρ.comp A.i) hr (ρ A.t)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.SpectralRestrictionStatement
