import Langlands.Stabilization.Local.Weighted.Expansions.Untwisting
import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Representation.Smooth.Schur.Statement
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-! # Spectral restriction to the twisting coset -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open BaseChange MeasureTheory HarmonicAnalysis

universe u v

/-- MW III.2.4, p. 328, the irreducibility criterion and the image statement
of (2) in integrated base point coordinates. -/
def SpectralFibreStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [SigmaCompactSpace G] [SigmaCompactSpace H]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists →
    Finite (D ⧸ (Subgroup.center H).map A.q) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure],
    (∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V),
      IsAdmissible ρ → ρ.IsIrreducible →
      ∃ h : IsAdmissible (ρ.comp A.i),
        twistedDistribution dg (ρ.comp A.i) h (ρ A.t) ≠ 0 →
        Representation.IsIrreducible (ρ.comp A.i)) ∧
    Submodule.span ℂ {δ : Distribution G |
      ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ H V),
        IsAdmissible ρ ∧ ρ.IsIrreducible ∧ ∃ h : IsAdmissible (ρ.comp A.i),
          δ = twistedDistribution dg (ρ.comp A.i) h (ρ A.t)} =
    Submodule.span ℂ {δ : Distribution G |
      ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module ℂ V) (π : Representation ℂ G V)
        (h : IsAdmissible π) (U : (Module.End ℂ V)ˣ), π.IsIrreducible ∧
        (∀ g, U * π.asGroupHom g = π.asGroupHom (θ g) * U) ∧
        δ = twistedDistribution dg π h U.val}

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.SpectralFibreStatement
