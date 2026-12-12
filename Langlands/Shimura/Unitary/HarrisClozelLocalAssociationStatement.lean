import Langlands.Shimura.Unitary.HarrisClozelPadicNonvanishing

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace
open AlgebraInvolution Langlands.QuotientIntegration Langlands.TraceFormula
  Langlands.HarmonicAnalysis Langlands.JacquetLanglands

/-- Small-support association at a regular twisted norm for the quasi-split unitary group. -/
def HarrisClozelLocalAssociationStatement : Prop :=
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
    ∀ (μG : Measure (GeneralLinear n E)) [μG.IsHaarMeasure]
      (μU : Measure (quasiSplitInvolution n c hc).unitary) [μU.IsHaarMeasure],
    ∀ δ : GeneralLinear n E, IsRegularSemisimple ((quasiSplitInvolution n c hc).twistedNorm δ) →
    ∃ U : Set (GeneralLinear n E), IsOpen U ∧ δ ∈ U ∧
      ∀ φ : SchwartzBruhat (GeneralLinear n E), Function.support (φ : GeneralLinear n E → ℂ) ⊆ U →
        ∃ f : SchwartzBruhat (quasiSplitInvolution n c hc).unitary,
          IsAssociated (quasiSplitInvolution n c hc) μG μU (φ : GeneralLinear n E → ℂ)
            (f : (quasiSplitInvolution n c hc).unitary → ℂ)

end Langlands.Shimura.ClozelPadicPlace
