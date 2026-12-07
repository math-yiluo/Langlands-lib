import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement
import Langlands.BaseChange.EllipticSupport

/-!
# Statement: `κ`-lifts of discrete series are `κ`-elliptic

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
5.3, proof of Corollary 2 (printed p. 152): by the character formula (3.11) (printed
pp. 144–146) and the linear independence of the characters of essentially square-integrable
representations on the elliptic set (Proposition 5.2, printed p. 151), the `κ`-lift `π` of an
irreducible square-integrable representation `τ` of `GL_m(E)` is `κ`-elliptic: its `κ`-twisted
character is not identically zero on the regular elliptic elements of `GL_{md}(F)`.

In the setting of `CyclicInductionDiscreteSeriesTemperedStatement` the statement is given in
distribution form. If `IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c` holds, then for every Haar measure
`μG` on `GL_{md}(F)` some Schwartz–Bruhat function `φ` supported in the regular elliptic set
(`IsEllipticSupported`) has `twistedDistribution μG π hπ A φ ≠ 0`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

/-- Henniart–Herb 5.3, proof of Corollary 2, from (3.11) and Proposition 5.2: the `κ`-twisted
distribution `φ ↦ tr(π(φ) ∘ A)` of an irreducible admissible `κ`-lift `π` of an irreducible
square-integrable representation of `GL_m(E)` is nonzero on some Schwartz–Bruhat function
supported in the regular elliptic set of `GL_{md}(F)`, for every Haar measure. -/
def CyclicInductionKappaLiftEllipticStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W)
      (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
      (A : Module.End ℂ V) (c : ℂ),
      τ.IsIrreducible → ∀ hτ : JacquetLanglands.IsSquareIntegrable τ, π.IsIrreducible →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c →
      letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
      haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
      ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure],
        ∃ φ : SchwartzBruhat (GeneralLinear (m * d) F),
          IsEllipticSupported (φ : GeneralLinear (m * d) F → ℂ) ∧
            twistedDistribution μG π hπ A φ ≠ 0

end Langlands.BaseChange
