import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.BaseChange.CyclicInductionDiscreteSeriesPairLFactorStatement
import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.BaseChange.CyclicInductionKappaLiftContragredientStatement
import Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorStatement
import Langlands.BaseChange.DegreeOneSigmaSelfPairEuler
import Langlands.BaseChange.PadicSquareIntegrableNotInduced
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SquareIntegrableSemisimplicity
import Langlands.Representation.CompactCoefficient.AdmissibleRetraction
import Langlands.Representation.LevelZero.Existence

/-!
# Reduction: the self-pair L-factor of a `κ`-lift of a discrete series

`CyclicInductionKappaLiftSelfPairLFactorReductionStatement` states that
`CyclicInductionKappaLiftSelfPairLFactorStatement` (Henniart–Herb 1995, 5.1, Theorem (b), with
`τ' = τ̌`) follows from two statements:

* `CyclicInductionDiscreteSeriesPairLFactorStatement` (Henniart–Herb 8.1, Theorem (B)):
  `L(s, π × π') = ∏_k L(s, τ × (τ' ∘ σ₀^k))` for `κ`-lifts `π`, `π'` of irreducible
  square-integrable `τ`, `τ'`;
* `CyclicInductionKappaLiftContragredientStatement` (Henniart–Herb 4.5, Proposition (c)): the
  contragredient `π̌` of a `κ`-lift `π` of `τ` is a `κ`-lift of `τ̌`;

and `cyclicInductionKappaLiftSelfPairLFactor_of_inputs` proves it, by applying the first statement
to `τ' = τ̌` and `π' = π̌`. The module also proves that the smooth contragredient of a
square-integrable representation of `GL_n` over a non-archimedean local field is
square-integrable. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis _root_.Polynomial

universe u v uV uW

/-- The smooth contragredient of a representation of `GL_n(K)` that is square-integrable modulo
the center is square-integrable modulo the center. -/
theorem isSquareIntegrable_smoothContragredient {K : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {X : Type uW}
    [AddCommGroup X] [Module ℂ X] {ρ : Representation ℂ (GeneralLinear n K) X}
    (hρ : JacquetLanglands.IsSquareIntegrable ρ) :
    JacquetLanglands.IsSquareIntegrable (smoothContragredient ρ) := by
  let := JacquetLanglands.centralQuotientMeasurableSpace K n
  have := JacquetLanglands.centralQuotientBorelSpace K n
  intro μ _
  have := centralQuotient_isInvInvariant K n μ
  exact (isSquareIntegrableModCentralSubgroup_center_iff _ μ).mp
    (HarishChandraSchwartz.IsSquareIntegrableModCentralSubgroup.smoothContragredient
      _ le_rfl μ (LevelZero.compactOpen_cofinal n)
      ((isSquareIntegrableModCentralSubgroup_center_iff _ μ).mpr (hρ μ)))

/-- `CyclicInductionKappaLiftSelfPairLFactorStatement` follows from the L-factor identity for
pairs of `κ`-lifts of discrete series and the `κ`-lifting of contragredients. -/
def CyclicInductionKappaLiftSelfPairLFactorReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesPairLFactorStatement.{u, v, uV, uW, uV, uW} →
    CyclicInductionKappaLiftContragredientStatement.{u, v, uV, uW} →
    CyclicInductionKappaLiftSelfPairLFactorStatement.{u, v, uV, uW}

/-- Proof of `CyclicInductionKappaLiftSelfPairLFactorReductionStatement`. The contragredient
`π̌` is a `κ`-lift of `τ̌`; both are irreducible, and `τ̌` is square-integrable. The pair identity
for `(π, π̌)` gives `L(s, π × π̌) = ∏_k L(s, τ × (τ̌ ∘ σ₀^k))`, and `τ̌ ∘ σ₀^k` is isomorphic
to `(τ ∘ σ₀^k)ˇ`. -/
theorem cyclicInductionKappaLiftSelfPairLFactor_of_inputs :
    CyclicInductionKappaLiftSelfPairLFactorReductionStatement.{u, v, uV, uW} := by
  intro hPair hDual F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W _ _ τ
    V _ _ π hπ A c hτirr hτ hπirr hlift
  obtain ⟨hτ'adm, hπ'adm, A', c', hlift'⟩ := hDual F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀
    W τ hτ.isAdmissible V π hπ A c hτirr hπirr hlift
  have hτ'irr : (smoothContragredient τ).IsIrreducible :=
    CompactSplitting.isIrreducible_smoothContragredient (LevelZero.compactOpen_cofinal m) τ
      hτ.isAdmissible hτirr
  have hπ'irr : (smoothContragredient π).IsIrreducible :=
    CompactSplitting.isIrreducible_smoothContragredient (LevelZero.compactOpen_cofinal (m * d)) π
      hπ hπirr
  have hτ'sq : JacquetLanglands.IsSquareIntegrable (smoothContragredient τ) :=
    isSquareIntegrable_smoothContragredient hτ
  obtain ⟨ψF, νF, ψE, νE, f, P, Q, hq, hP, hQ, hPQ⟩ := hPair F E σ₀ d m m hcyc hm hm κ hκ hker
    b e₀ e₀ he₀ he₀ hσe₀ hσe₀ W τ (SmoothDual τ) (smoothContragredient τ) V π hπ A c
    (SmoothDual π) (smoothContragredient π) hπ'adm A' c' hτirr hτ hτ'irr hτ'sq hπirr hπ'irr
    hlift hlift'
  refine ⟨ψF, νF, ψE, νE, f, P, Q, hq, hP, fun k hk => ?_, hPQ⟩
  have e := (smoothContragredientCompEquiv τ (entrywiseAutContinuous (σ₀ ^ k) m)).symm
  rw [entrywiseAutContinuous_toMonoidHom] at e
  exact (AllField.RankinSelberg.IsPadicRankLPolynomial.congr_equiv
    (Representation.Equiv.refl τ) e).mp (hQ k hk)

end Langlands.BaseChange
