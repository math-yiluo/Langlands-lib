import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement

/-!
# Statement: `κ`-lifts of generic unitary representations for cyclic automorphic induction

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
Theorem 5.6 (printed p. 153) applied to generic unitary representations, as in Henniart–Lemaire,
*Formules de caractères pour l'induction automorphe* (2010), 2.9 (printed pp. 52–53). For a
cyclic extension `E/F` of degree `d` of nonarchimedean local fields of characteristic zero, every
irreducible admissible unitarizable generic representation `τ` of `GL_m(E)` has a `κ`-lift
(`IsKappaLift`) to `GL_{md}(F)` that is irreducible, admissible, unitarizable and generic, with
the conclusion in the shape of `CyclicInductionDiscreteSeriesLiftStatement`. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

/-- Every irreducible admissible unitarizable representation of `GL_m(E)` that is generic for
some nontrivial continuous unitary additive character of `E` has a `κ`-lift to `GL_{md}(F)` that
is irreducible, admissible, unitarizable and generic, for the transfer factor defined by `e₀`. The
space of the lift lies in `Type (max u uV)`. -/
def CyclicInductionGenericUnitaryLiftStatement : Prop :=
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
        π.IsIrreducible ∧ IsUnitarizable π ∧
        (∃ (r : ℕ) (hr : r + 1 = m * d) (ψ : UnitaryAdditiveCharacter F),
          Whittaker.IsGeneric ψ r
            (π.comp (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)) ∧
        IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c

end Langlands.BaseChange
