import Langlands.AllField.Representation.RankinSelberg.TemperedTypeLFactorData
import Langlands.BaseChange.PseudoCoefficient
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Classification.Supercuspidal

/-!
# Statements: poles of Rankin–Selberg L-factors at `s = 0` and `s = -1`

Two statements of Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions* (1983),
for a nonarchimedean local field `K` of characteristic zero given by instances
(`IsNonarchimedeanLocalField`), with the L-polynomials `L(s, π × σ) = 1 / P(q^{-s})` of
`AllField.RankinSelberg.IsPadicRankLPolynomial`, where `q` is the residue cardinality of `K`:

* `LocalFieldSupercuspidalPairPolesStatement`: for irreducible square-integrable supercuspidal
  `τ`, `τ'` of `GL_n(K)`, the L-polynomial `Q` of `τ × τ̌'` has `Q(q) ≠ 0` (no pole at
  `s = -1`), has `1` as a root of multiplicity at most one (the pole at `s = 0` is at most
  simple), and `Q(1) = 0` exactly when `τ ≅ τ'` (JPSS, Proposition (8.1)).
* `LocalFieldTemperedSelfPairSupercuspidalityStatement`: an irreducible tempered `π` of
  `GL_n(K)`, `n > 0`, whose self-pair L-polynomial `P` of `π × π̌` has `1` as a root of
  multiplicity at most one and `P(q) ≠ 0` is supercuspidal (JPSS (8.1), (8.2) and (8.4), with
  the description of tempered representations as products of discrete series).

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RankinSelberg

open MeasureTheory HarmonicAnalysis _root_.Polynomial

universe u uV uW

/-- JPSS 1983, Proposition (8.1), for square-integrable supercuspidals of the same rank: if `τ`,
`τ'` are irreducible, supercuspidal and square-integrable representations of `GL_n(K)`, `n > 0`,
and `L(s, τ × τ̌') = 1 / Q(q^{-s})`, then `Q(q) ≠ 0`, the multiplicity of `1` as a root of `Q`
is at most one, and `Q(1) = 0` if and only if `τ` and `τ'` are isomorphic. -/
def LocalFieldSupercuspidalPairPolesStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ), 0 < n →
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear n K) V) (τ' : Representation ℂ (GeneralLinear n K) W),
      τ.IsIrreducible → GeneralLinear.IsSupercuspidal τ → JacquetLanglands.IsSquareIntegrable τ →
      τ'.IsIrreducible → GeneralLinear.IsSupercuspidal τ' →
      JacquetLanglands.IsSquareIntegrable τ' →
      ∀ (ψ : UnitaryAdditiveCharacter K) (ν : letI := borel K; AdditiveHaarMeasure K) (Q : ℂ[X]),
        AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν τ (smoothContragredient τ') Q →
        Q.eval ((LocalFieldData.ofInstances K).residueCardinality : ℂ) ≠ 0 ∧
          Q.rootMultiplicity 1 ≤ 1 ∧ (Q.IsRoot 1 ↔ Nonempty (τ.Equiv τ'))

/-- Supercuspidality of tempered representations from the self-pair (JPSS 1983, (8.1), (8.2) and
(8.4)):
an irreducible tempered representation `π` of `GL_n(K)`, `n > 0`, such that
`L(s, π × π̌) = 1 / P(q^{-s})` has at most a simple pole at `s = 0` (`1` is a root of `P` of
multiplicity at most one) and no pole at `s = -1` (`P(q) ≠ 0`) is supercuspidal. -/
def LocalFieldTemperedSelfPairSupercuspidalityStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ), 0 < n →
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n K) V),
      π.IsIrreducible → BaseChange.IsTemperedRep π →
      ∀ (ψ : UnitaryAdditiveCharacter K) (ν : letI := borel K; AdditiveHaarMeasure K) (P : ℂ[X]),
        AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π (smoothContragredient π) P →
        P.rootMultiplicity 1 ≤ 1 →
        P.eval ((LocalFieldData.ofInstances K).residueCardinality : ℂ) ≠ 0 →
        GeneralLinear.IsSupercuspidal π

end Langlands.RankinSelberg
