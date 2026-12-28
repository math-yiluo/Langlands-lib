import Langlands.Stabilization.Local.Weighted.Expansions.CosetIntegral
import Langlands.Stabilization.Local.Weighted.Expansions.DualProjection
import Langlands.Stabilization.Local.Weighted.Expansions.SpectralFibre

/-! # The dual integral of distribution characters on the twisting fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory HarmonicAnalysis BaseChange

universe v

/-- MW III.2.4(1) in the normalization given by the action of the ambient
representation at the base point of the twisting coset. -/
def TraceProjectionStatement : Prop :=
  ∀ {G H D : Type} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] [IsTopologicalGroup D]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace D]
    [BorelSpace G] [BorelSpace H] [BorelSpace D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
    [SecondCountableTopology G] [SecondCountableTopology H] [SecondCountableTopology D]
    [T2Space G] [T2Space H] [T2Space D]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [LocallyCompactSpace D]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H] [TotallyDisconnectedSpace D]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists →
    Finite (D ⧸ (Subgroup.center H).map A.q) →
    ∀ {dg : Measure G} {dh : Measure H} {μ : Measure D} {ν : Measure (PontryaginDual D)}
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh.IsMulRightInvariant] [μ.IsHaarMeasure]
    [ν.IsHaarMeasure], LevelVolume A.i A.q dg dh μ → IsDualHaar μ ν →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
      (ha : IsAdmissible ρ), ρ.IsIrreducible →
    ∃ hr : IsAdmissible (ρ.comp A.i), ∀ f : SchwartzBruhat H,
      ∃ (R : SchwartzBruhat G) (W : PontryaginDual D → SchwartzBruhat H),
        (∀ g, R g = f (A.j g)) ∧ (∀ κ h, W κ h = (κ (A.q h) : ℂ) * f h) ∧
        Integrable (fun κ => Character.distribution dh ρ ha (W κ) * (κ (A.q A.t) : ℂ)⁻¹) ν ∧
        (∫ κ, Character.distribution dh ρ ha (W κ) * (κ (A.q A.t) : ℂ)⁻¹ ∂ν) =
          twistedDistribution dg (ρ.comp A.i) hr (ρ A.t) R

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TraceProjectionStatement
