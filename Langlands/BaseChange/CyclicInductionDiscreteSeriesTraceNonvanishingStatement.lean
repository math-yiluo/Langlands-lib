import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement

/-!
# Statement: a transferable regular test with nonzero trace on a discrete series

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
§8.12 (printed p. 178), for a nonarchimedean local field `F` of characteristic zero. Let `E/F`
be a cyclic extension of degree `d` with generator `σ₀` and `κ`, `b`, `e₀` the transfer data of
`CyclicInductionDiscreteSeriesLiftStatement`. For every irreducible square-integrable
representation `τ` of `GL_m(E)` and every Haar measure on `GL_m(E)` there is a Schwartz–Bruhat
function `f` on `GL_m(E)`, supported in the elements regular semisimple in `GL_{md}(F)` and
satisfying the condition `IsKappaTransferCompatible` of Theorem 3.8 (ii), with `tr τ(f) ≠ 0`.
See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uW

/-- Henniart–Herb, §8.12. Every irreducible square-integrable representation `τ` of `GL_m(E)`
has a nonzero trace on some Schwartz–Bruhat function `f` on `GL_m(E)` that is supported in the
elements regular semisimple in `GL_{md}(F)` and satisfies the transfer condition
`IsKappaTransferCompatible` of Theorem 3.8 (ii), for any Haar measure on `GL_m(E)`. -/
def CyclicInductionDiscreteSeriesTraceNonvanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W),
      τ.IsIrreducible → ∀ hτ : JacquetLanglands.IsSquareIntegrable τ,
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
      haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear m E) := borel _
      haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
      ∀ (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
        ∃ f : SchwartzBruhat (GeneralLinear m E),
          (∀ h : GeneralLinear m E, f h ≠ 0 →
            IsRegularSemisimple (restrictionEmbedding b m h)) ∧
          IsKappaTransferCompatible b κ σ₀ e₀ μH f ∧
          Character.distribution μH τ hτ.isAdmissible f ≠ 0

end Langlands.BaseChange
