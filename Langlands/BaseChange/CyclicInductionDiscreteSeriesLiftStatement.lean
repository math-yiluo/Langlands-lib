import Langlands.BaseChange.KappaLift
import Langlands.ClassFieldTheory.Local.Norms
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Unitary.Basic
import Langlands.Representation.Whittaker.GeneralLinear
import Mathlib.RepresentationTheory.Irreducible

/-!
# Statement: `κ`-lifts of discrete series for cyclic automorphic induction

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
Theorem 8.1 (A)(i) (printed p. 173), for a nonarchimedean local field `F` of characteristic
zero. Let `E/F` be a cyclic extension of degree `d` with generator `σ₀`, `κ` a character of
`F^×` whose kernel is the norm group of `E`, `b` an `F`-basis of `E` and `e₀ ≠ 0` in `E` with
`σ₀ e₀ = (−1)^{m(d−1)} e₀`. Every irreducible square-integrable representation `τ` of
`GL_m(E)` has a `κ`-lift (`IsKappaLift`) that is irreducible, unitarizable, admissible and
generic. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

/-- Henniart–Herb, Theorem 8.1 (A)(i), in characteristic zero. Every irreducible
square-integrable representation of `GL_m(E)` has a `κ`-lift to `GL_{md}(F)` that is
irreducible, admissible, unitarizable and generic. -/
def CyclicInductionDiscreteSeriesLiftStatement : Prop :=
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
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      ∃ (V : Type uV) (_ : AddCommGroup V) (_ : Module ℂ V)
        (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
        (A : Module.End ℂ V) (c : ℂ),
        π.IsIrreducible ∧ IsUnitarizable π ∧
        (∃ (r : ℕ) (hr : r + 1 = m * d) (ψ : UnitaryAdditiveCharacter F),
          Whittaker.IsGeneric ψ r
            (π.comp (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)) ∧
        IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c

end Langlands.BaseChange
