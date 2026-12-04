import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement
import Langlands.BaseChange.PseudoCoefficient

/-!
# Statement: `κ`-lifts of discrete series are tempered

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
5.3, Corollary 2 (printed p. 152), with 5.1, Theorem (a)(i) (printed p. 151): the `κ`-lift of an
irreducible square-integrable representation of `GL_m(E)` is `κ`-discrete, in particular tempered
(Henniart–Lemaire, *Formules de caractères pour l'induction automorphe* (2010), 2.9, printed
p. 53). In the setting of `CyclicInductionDiscreteSeriesLiftStatement`, every irreducible
admissible representation `π` of `GL_{md}(F)` that is a `κ`-lift of an irreducible
square-integrable `τ` is tempered (`IsTemperedRep`). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

/-- Henniart–Herb 5.3, Corollary 2: an irreducible admissible `κ`-lift of an irreducible
square-integrable representation of `GL_m(E)`, for the transfer factor defined by `e₀`, is
tempered. -/
def CyclicInductionDiscreteSeriesTemperedStatement : Prop :=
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
      IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c → IsTemperedRep π

end Langlands.BaseChange
