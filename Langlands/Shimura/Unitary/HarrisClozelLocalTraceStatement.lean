import Langlands.Shimura.Unitary.HarrisClozelPadicNonvanishing

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace
open AlgebraInvolution Langlands.QuotientIntegration Langlands.TraceFormula
  Langlands.HarmonicAnalysis Langlands.JacquetLanglands

/-- Nonvanishing of the twisted trace in every open neighbourhood of a single regular
point, for the quasi-split conjugate inverse-transpose twist. -/
def HarrisClozelLocalTraceStatement : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [CharZero k] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra k E] [FiniteDimensional k E] [IsModuleTopology k E],
    Module.finrank k E = 2 →
    ∀ (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x), c ≠ AlgEquiv.refl →
    ∀ n : ℕ,
    haveI := LocalFieldTopology.generalLinear_t2Space E n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n E) V)
      (hρ : IsAdmissible ρ), ρ.IsIrreducible →
      ∀ I : Representation.Equiv ρ
          (ρ.comp (quasiSplitInvolution n c hc).inverseUnits.toMonoidHom),
      ∀ (μG : Measure (GeneralLinear n E)) [μG.IsHaarMeasure],
      ∃ δ : GeneralLinear n E, IsRegularSemisimple ((quasiSplitInvolution n c hc).twistedNorm δ) ∧
        ∀ U : Set (GeneralLinear n E), IsOpen U → δ ∈ U →
          ∃ φ : SchwartzBruhat (GeneralLinear n E),
            Function.support (φ : GeneralLinear n E → ℂ) ⊆ U ∧
            IsThetaRegularSupported (quasiSplitInvolution n c hc) (φ : GeneralLinear n E → ℂ) ∧
            Langlands.BaseChange.twistedDistribution μG ρ hρ I.toLinearMap φ ≠ 0

end Langlands.Shimura.ClozelPadicPlace
