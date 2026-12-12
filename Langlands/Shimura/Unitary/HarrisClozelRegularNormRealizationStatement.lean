import Langlands.Shimura.Unitary.HarrisClozelPadicNonvanishing

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace
open AlgebraInvolution Langlands.QuotientIntegration Langlands.TraceFormula
  Langlands.HarmonicAnalysis Langlands.JacquetLanglands

/-- A regular twisted norm is conjugate over the quadratic field to a unitary point. -/
def HarrisClozelRegularNormRealizationStatement : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [CharZero k] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra k E] [FiniteDimensional k E] [IsModuleTopology k E],
    Module.finrank k E = 2 →
    ∀ (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x), c ≠ AlgEquiv.refl →
    ∀ (n : ℕ) (δ : GeneralLinear n E),
      IsRegularSemisimple ((quasiSplitInvolution n c hc).twistedNorm δ) →
        ∃ γ : (quasiSplitInvolution n c hc).unitary,
          IsConj ((quasiSplitInvolution n c hc).twistedNorm δ) (γ : GeneralLinear n E)

end Langlands.Shimura.ClozelPadicPlace
