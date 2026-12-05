import Langlands.AllField.Representation.RankinSelberg.TemperedTypeLFactorData
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement

/-!
# Statement: the Rankin–Selberg L-factor of a pair of `κ`-lifts of discrete series

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
8.1, Theorem (B) (printed p. 173), the L-function identity. Let `E / F` be cyclic of degree `d`
with generator `σ₀`, let `τ` and `τ'` be irreducible square-integrable representations of
`GL_m(E)` and `GL_{m'}(E)`, and let `π` and `π'` be irreducible admissible `κ`-lifts of `τ` and
`τ'` to `GL_{md}(F)` and `GL_{m'd}(F)`. Then

`L(s, π × π') = ∏_{0 ≤ k < d} L(s, τ × (τ' ∘ σ₀^k))`.

With `L(s, π × π') = 1 / P(q_F^{-s})`, `L(s, τ × (τ' ∘ σ₀^k)) = 1 / Q_k(q_E^{-s})` and
`q_E = q_F^f`, this is `P = ∏_k Q_k(X^f)`. Henniart–Herb prove it by a global argument
(8.14–8.16, printed pp. 180–184). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands _root_.Polynomial

universe u v uV uW uV' uW'

/-- Henniart–Herb 8.1, Theorem (B), L-function part: for irreducible admissible `κ`-lifts `π`,
`π'` of irreducible square-integrable representations `τ` of `GL_m(E)` and `τ'` of `GL_{m'}(E)`,
there are nontrivial additive characters `ψ_F`, `ψ_E`, Haar measures `ν_F`, `ν_E`, an exponent `f`
with `q_E = q_F^f`, and polynomials with `L(s, π × π') = 1 / P(q_F^{-s})`,
`L(s, τ × (τ' ∘ σ₀^k)) = 1 / Q_k(q_E^{-s})` for `0 ≤ k < d`, and `P = ∏_{k < d} Q_k(X^f)`. -/
def CyclicInductionDiscreteSeriesPairLFactorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m m' : ℕ), IsCyclicAlgebra σ₀ d → 0 < m → 0 < m' →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ e₀' : E), e₀ ≠ 0 → e₀' ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ → σ₀ e₀' = (-1) ^ (m' * (d - 1)) * e₀' →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W)
      (W' : Type uW') [AddCommGroup W'] [Module ℂ W']
      (τ' : Representation ℂ (GeneralLinear m' E) W')
      (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
      (A : Module.End ℂ V) (c : ℂ)
      (V' : Type uV') [AddCommGroup V'] [Module ℂ V']
      (π' : Representation ℂ (GeneralLinear (m' * d) F) V') (hπ' : IsAdmissible π')
      (A' : Module.End ℂ V') (c' : ℂ),
      τ.IsIrreducible → ∀ hτ : JacquetLanglands.IsSquareIntegrable τ,
      τ'.IsIrreducible → ∀ hτ' : JacquetLanglands.IsSquareIntegrable τ',
      π.IsIrreducible → π'.IsIrreducible →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      haveI := LocalFieldTopology.generalLinear_t2Space F (m' * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m' * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m' * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m'
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m'
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m'
      IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c →
      IsKappaLift b κ σ₀ e₀' τ' hτ'.isAdmissible π' hπ' A' c' →
      ∃ (ψF : UnitaryAdditiveCharacter F) (νF : letI := borel F; AdditiveHaarMeasure F)
        (ψE : UnitaryAdditiveCharacter E) (νE : letI := borel E; AdditiveHaarMeasure E)
        (f : ℕ) (P : ℂ[X]) (Q : ℕ → ℂ[X]),
        (LocalFieldData.ofInstances E).residueCardinality =
            (LocalFieldData.ofInstances F).residueCardinality ^ f ∧
          AllField.RankinSelberg.IsPadicRankLPolynomial ψF νF π π' P ∧
          (∀ k < d, AllField.RankinSelberg.IsPadicRankLPolynomial ψE νE τ
            (τ'.comp (entrywiseAut (σ₀ ^ k) m').toMonoidHom) (Q k)) ∧
          P = ∏ k ∈ Finset.range d, (Q k).comp (X ^ f)

end Langlands.BaseChange
