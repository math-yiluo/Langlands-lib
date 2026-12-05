import Langlands.AllField.Representation.RankinSelberg.TemperedTypeLFactorData
import Langlands.BaseChange.PseudoCoefficient
import Langlands.Representation.Unitary.Basic
import Langlands.Representation.Whittaker.GeneralLinear

/-!
# Statement: unitary generic representations with a pole-free self-pair L-function are tempered

For a nonarchimedean local field `K` of characteristic zero given by instances
(`IsNonarchimedeanLocalField`), with the L-polynomials `L(s, π × σ) = 1 / P(q^{-s})` of
`AllField.RankinSelberg.IsPadicRankLPolynomial`, where `q` is the residue cardinality of `K`:
an irreducible admissible unitarizable generic representation `π` of `GL_n(K)` such that
`L(s, π × π̌)` has no pole in the half-plane `Re s > 0` (the L-polynomial `P` of `π × π̌` has no
zero in the open unit disk) is tempered (`BaseChange.IsTemperedRep`).

It follows from the description of generic representations as irreducible standard modules
with the product formula for their L-factors (Jacquet, Piatetski-Shapiro and Shalika,
*Rankin–Selberg convolutions* (1983), (9.4)), the symmetry of the Langlands data of a
unitarizable representation, and the pole at `s = 0` of `L(s, δ × δ̌)` for square-integrable `δ`
(JPSS (8.2)). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RankinSelberg

open MeasureTheory HarmonicAnalysis _root_.Polynomial

universe u uV

/-- An irreducible admissible unitarizable generic representation `π` of `GL_n(K)` whose
self-pair L-function `L(s, π × π̌) = 1 / P(q^{-s})` has no pole with `Re s > 0` (`P` has no zero
`z` with `‖z‖ < 1`) is tempered. Genericity is the existence of a Whittaker functional for some
nontrivial additive character, after identifying `GL_n` with `GL_{r+1}`. -/
def LocalFieldUnitaryGenericSelfPairTemperedStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ)
    (V : Type uV) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n K) V),
    π.IsIrreducible → IsAdmissible π → IsUnitarizable π →
    (∃ (r : ℕ) (hr : r + 1 = n) (ψ : UnitaryAdditiveCharacter K),
      Whittaker.IsGeneric ψ r (π.comp (GeneralLinear.reindex (R := K) (finCongr hr)).toMonoidHom)) →
    ∀ (ψ : UnitaryAdditiveCharacter K) (ν : letI := borel K; AdditiveHaarMeasure K) (P : ℂ[X]),
      AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π (smoothContragredient π) P →
      (∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) →
      BaseChange.IsTemperedRep π

end Langlands.RankinSelberg
