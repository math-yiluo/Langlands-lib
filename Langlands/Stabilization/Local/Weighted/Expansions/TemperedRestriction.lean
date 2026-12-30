import Langlands.Stabilization.Local.Weighted.Expansions.TemperedFibre
import Langlands.Stabilization.Local.Weighted.Expansions.SpectralRestriction

/-! # Restriction of the tempered spectral span -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory HarmonicAnalysis BaseChange

universe u v

section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G ⧸ Subgroup.center G)]
  (dg : Measure G) [dg.IsHaarMeasure]
  (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]

/-- Ambient irreducible tempered characters inside the spectral span. -/
def temperedGenerators : Set (Submodule.span ℂ (ambientCharacters.{u,v} dg)) :=
  {δ | ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ G V)
    (h : IsTemperedModCenter ρ μ), ρ.IsIrreducible ∧
      δ.val = Character.distribution dg ρ h.isAdmissible}

/-- The tempered twisted span in base point coordinates. -/
def twistedTempered (θ : G ≃* G) : Submodule ℂ (Distribution G) :=
  Submodule.span ℂ {δ : Distribution G |
    ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module ℂ V) (π : Representation ℂ G V)
      (h : IsTemperedModCenter π μ) (U : (Module.End ℂ V)ˣ), π.IsIrreducible ∧
      (∀ g, U * π.asGroupHom g = π.asGroupHom (θ g) * U) ∧
      δ = twistedDistribution dg π h.isAdmissible U.val}

end

/-- The map of III.2.4(2) carries the ambient tempered span onto the
twisted tempered span. -/
def TemperedRestrictionStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    [MeasurableSpace (H ⧸ Subgroup.center H)] [BorelSpace (H ⧸ Subgroup.center H)]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists →
    Finite (D ⧸ (Subgroup.center H).map A.q) →
    (∀ g ∈ Subgroup.center G, θ g = g) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dh : Measure H) [dh.IsHaarMeasure],
    ∃! L : Submodule.span ℂ (ambientCharacters.{u,v} dh) →ₗ[ℂ] Distribution G,
      LinearMap.range L = twistedSpectrum.{u,v} dg θ ∧
      (∀ (V : Type v) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
        (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible),
        ∃ hr : IsAdmissible (ρ.comp A.i),
          L ⟨Character.distribution dh ρ ha, Submodule.subset_span
            (show Character.distribution dh ρ ha ∈ ambientCharacters.{u,v} dh from
              ⟨V, _, _, ρ, ha, hi, rfl⟩)⟩ = twistedDistribution dg (ρ.comp A.i) hr (ρ A.t)) ∧
      ∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]
        (ν : Measure (H ⧸ Subgroup.center H)) [ν.IsHaarMeasure],
        Submodule.map L (Submodule.span ℂ (temperedGenerators.{u,v} dh ν)) =
          twistedTempered.{u,v} dg μ θ

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TemperedRestrictionStatement
