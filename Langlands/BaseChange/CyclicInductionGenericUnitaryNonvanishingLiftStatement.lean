import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement

/-!
# Statement: `κ`-lifts of generic unitary representations with nonvanishing twisted trace

For a cyclic extension `E/F` of degree `d` of nonarchimedean local fields of characteristic zero,
every irreducible admissible unitarizable generic representation `τ` of `GL_m(E)` has a `κ`-lift
(`IsKappaLift`) to `GL_{md}(F)` whose twisted distribution `φ ↦ tr(π(φ) ∘ A)` does not vanish on
the Schwartz–Bruhat functions supported in the regular semisimple set. This is what the global
comparison of Henniart–Lemaire (2010), 4.10, uses of the lift of a generic unitary component; the
lift is that of Henniart–Herb, Theorem 5.6, as in Henniart–Lemaire, 2.9. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

/-- Every admissible unitarizable representation of `GL_m(E)` that is generic for some nontrivial
continuous unitary additive character of `E` has a `κ`-lift `π` to `GL_{md}(F)`, for the transfer
factor defined by `e₀`, with operator `A` and constant `c`, such that for every Haar measure on
`GL_{md}(F)` some Schwartz–Bruhat function `φ` supported in the regular semisimple set has
`tr(π(φ) ∘ A) ≠ 0`. The space of the lift lies in `Type (max u uV)`. -/
def CyclicInductionGenericUnitaryNonvanishingLiftStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W) (hτ : IsAdmissible τ),
      IsUnitarizable τ →
      (∃ (r : ℕ) (hr : r + 1 = m) (ψ : UnitaryAdditiveCharacter E),
        Whittaker.IsGeneric ψ r
          (τ.comp (GeneralLinear.reindex (R := E) (finCongr hr)).toMonoidHom)) →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      ∃ (V : Type (max u uV)) (_ : AddCommGroup V) (_ : Module ℂ V)
        (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
        (A : Module.End ℂ V) (c : ℂ),
        IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c ∧
        letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
        haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
        ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure],
          ∃ φ : SchwartzBruhat (GeneralLinear (m * d) F),
            IsRegularSupported (φ : GeneralLinear (m * d) F → ℂ) ∧
              twistedDistribution μG π hπ A φ ≠ 0

end Langlands.BaseChange
