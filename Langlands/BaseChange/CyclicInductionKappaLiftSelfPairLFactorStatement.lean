import Langlands.AllField.Representation.RankinSelberg.TemperedTypeLFactorData
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement

/-!
# Statement: the self-pair L-factor of a `κ`-lift of a discrete series

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
5.1, Theorem (b) (printed p. 151), for `τ' = τ̌` as in the proof of Proposition 5.5 (printed
p. 152). In the setting of `CyclicInductionDiscreteSeriesTemperedStatement`, let `π` be an
irreducible admissible `κ`-lift of an irreducible square-integrable `τ` of `GL_m(E)`. Then the
Rankin–Selberg L-function of `π × π̌` is the product over the Galois group of those of
`τ × (τ ∘ σ₀^k)ˇ`:

`L(s, π × π̌) = ∏_{0 ≤ k < d} L(s, τ × (τ ∘ σ₀^k)ˇ)`.

With `L(s, π × π̌) = 1 / P(q_F^{-s})`, `L(s, τ × (τ ∘ σ₀^k)ˇ) = 1 / Q_k(q_E^{-s})` and
`q_E = q_F^f`, this is `P = ∏_k Q_k(X^f)`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands _root_.Polynomial

universe u v uV uW

/-- Henniart–Herb 5.1, Theorem (b), with `τ' = τ̌`: for an irreducible admissible `κ`-lift `π` of
an irreducible square-integrable representation `τ` of `GL_m(E)`, there are nontrivial additive
characters `ψ_F`, `ψ_E`, Haar measures `ν_F`, `ν_E`, an exponent `f` with `q_E = q_F^f`, and
polynomials with `L(s, π × π̌) = 1 / P(q_F^{-s})`, `L(s, τ × (τ ∘ σ₀^k)ˇ) = 1 / Q_k(q_E^{-s})` for
`0 ≤ k < d`, and `P = ∏_{k < d} Q_k(X^f)`. -/
def CyclicInductionKappaLiftSelfPairLFactorStatement : Prop :=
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
      ∃ (ψF : UnitaryAdditiveCharacter F) (νF : letI := borel F; AdditiveHaarMeasure F)
        (ψE : UnitaryAdditiveCharacter E) (νE : letI := borel E; AdditiveHaarMeasure E)
        (f : ℕ) (P : ℂ[X]) (Q : ℕ → ℂ[X]),
        (LocalFieldData.ofInstances E).residueCardinality =
            (LocalFieldData.ofInstances F).residueCardinality ^ f ∧
          AllField.RankinSelberg.IsPadicRankLPolynomial ψF νF π (smoothContragredient π) P ∧
          (∀ k < d, AllField.RankinSelberg.IsPadicRankLPolynomial ψE νE τ
            (smoothContragredient (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom)) (Q k)) ∧
          P = ∏ k ∈ Finset.range d, (Q k).comp (X ^ f)

end Langlands.BaseChange
