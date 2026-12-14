import Langlands.Representation.Shahidi.AdjacentForwardTest
import Langlands.Representation.RankinSelberg.AdjacentRankCorankGammaContinuation
import Langlands.Representation.RankinSelberg.AdjacentRankGammaComparison

/-! # Evaluation of the adjacent functional equation at convergent parameters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open HarmonicAnalysis.BilateralLaurentSeries RankinSelberg.BilateralSpectralEvaluation
open RankinSelberg.TwoBlockFirstBlockLaurent RankinSelberg.Padic

universe uF uV uW

/-- An absolutely summable bilateral expansion at every parameter. -/
def HasFullBilateralExpansion (q : ℕ) (a : BilateralLaurentSeries) (I : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, Summable (fun k : ℤ => ‖a k * spectralPoint q s ^ k‖) ∧
    HasSum (fun k : ℤ => a k * spectralPoint q s ^ k) (I s)

theorem HasFullBilateralExpansion.eval {q : ℕ} (hq : 1 < q) {a : BilateralLaurentSeries}
    {I : ℂ → ℂ} {R : RationalFunctions} (ha : HasFullBilateralExpansion q a I)
    (hR : HasRationalContinuation q I R) (s : ℂ) :
    R.denom.eval (spectralPoint q s) ≠ 0 ∧ I s = R.eval (RingHom.id ℂ) (spectralPoint q s) := by
  have hnum : laurentToRatFunc R.num.toLaurent = algebraMap (Polynomial ℂ) RationalFunctions R.denom * R := by
    rw [laurentToRatFunc_toLaurent]
    exact ((div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))).mp
      (RatFunc.num_div_denom R)).trans (mul_comm _ _)
  have he := cleared_series_eq hq hnum hR (a := a) ⟨0, fun t _ => ha t⟩
  let x := spectralUnit (Nat.zero_lt_one.trans hq) s
  have hm := hasSum_laurent_smul x R.denom.toLaurent a (I s) (ha s).2
  have hn := hasSum_ofLaurentPolynomial x R.num.toLaurent
  rw [← he] at hn
  have hval : R.num.eval (spectralPoint q s) = R.denom.eval (spectralPoint q s) * I s := by
    simpa only [laurentEval_toLaurent, x, coe_spectralUnit] using hn.unique hm
  have hd : R.denom.eval (spectralPoint q s) ≠ 0 := by
    intro hz
    obtain ⟨A, B, h⟩ := R.isCoprime_num_denom
    have heq := congrArg (Polynomial.eval (spectralPoint q s)) h
    simp [Polynomial.eval_add, Polynomial.eval_mul, hval, hz] at heq
  refine ⟨hd, ?_⟩
  simp only [RatFunc.eval, Polynomial.eval₂_id]
  exact (eq_div_iff hd).mpr ((mul_comm _ _).trans hval.symm)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "abv" => normalizedAbsoluteValue T
local notation "qF" => PadicField.TopologicalData.residueCardinality T
local notation "r" => (n + 1)
local notation "Q" => LeftUnipotentQuotient n F.Carrier
variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : Measure (LeftUnipotentQuotient n F.Carrier))

theorem adjacentContinuation_eval (U : WhittakerFunctions ψ r) (W : InverseWhittakerFunctions ψ n)
    (hi : ∀ s, CorankOneConverges ψ abv ν U W s) {R : RationalFunctions}
    (hR : HasRationalContinuation qF (corankOneIntegral ψ abv ν U W) R) (s : ℂ) :
    R.denom.eval (spectralPoint qF s) ≠ 0 ∧
    corankOneIntegral ψ abv ν U W s = R.eval (RingHom.id ℂ) (spectralPoint qF s) := by
  have ha : HasFullBilateralExpansion qF (corankCoefficientSeries F ψ ν U W)
      (corankOneIntegral ψ abv ν U W) := fun t => corankOneSliceExpansion F ψ U W ν t (hi t)
  exact ha.eval (T).residueCardinality_gt_one hR s

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {V' : Type uW} [AddCommGroup V'] [Module ℂ V']
  (π : Representation ℂ (GeneralLinear (n + 1 + 1) F.Carrier) V)
  (τ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V')
  (ℓ : glFunctionals ψ (n + 1) π) (ℓ' : glInverseFunctionals ψ n τ)

set_option maxHeartbeats 2600000 in
/-- Evaluate the actual dual integral when the forward integral is constant
and the dual one converges everywhere. -/
theorem adjacentGamma_dual_eval (μ : AdditiveHaarMeasure F.Carrier) (Γ : RationalFunctions)
    (hΓ : UnequalRankGammaEquation (Nat.lt_succ_self n) qF ψ abv ν μ π τ ℓ ℓ' Γ) :
    ∃ ζ : ℂˣ, HasModelMinusOneScalar τ ℓ' ζ ∧
    ∀ (U : (coefficientModel π ℓ).toSubmodule) (W : (coefficientModel τ ℓ').toSubmodule) (c : ℂ),
      (∀ s, corankOneIntegral ψ abv ν U.val W.val s = c) →
      let D := firstDualFunction ψ r U.val
      let D' := secondDualFunction ψ n W.val
      (∀ s, CorankOneConverges (ψ.scale (-1)) abv ν D D' s) →
      ∀ s : ℂ, Γ.denom.eval (spectralPoint qF (1 - s)) ≠ 0 →
        corankOneIntegral (ψ.scale (-1)) abv ν D D' s =
          (ζ : ℂ) ^ r * (Γ.eval (RingHom.id ℂ) (spectralPoint qF (1 - s)) * c) := by
  obtain ⟨ζ, hζ, h⟩ := hΓ
  refine ⟨ζ, hζ, ?_⟩
  intro U W c hc D D' hi s hs
  obtain ⟨R, Rd, hR, hRd, hfe⟩ := (h 0 0 rfl).2 U W
  have hC : HasRationalContinuation qF
      (unequalRankIntegralAt 0 0 rfl ψ abv ν (rectangularMeasure μ 0 r) U.val W.val) (RatFunc.C c) := by
    refine ⟨0, fun t _ => ⟨by simp, ?_⟩⟩
    rw [← corankOneIntegral_eq_zeroZero F ψ ν μ U.val W.val t, hc, RatFunc.eval_C, RingHom.id_apply]
  have hRC := hR.unique (T).residueCardinality_gt_one hC
  subst R
  have hde : dualUnequalRankModelIntegralAt (Nat.lt_succ_self n) 0 0 rfl ψ abv ν μ π τ ℓ ℓ' U W =
      corankOneIntegral (ψ.scale (-1)) abv ν D D' :=
    funext (adjacentRank_dualUnequalRankIntegral_eq_corank F ψ ν μ π τ ℓ ℓ' U W)
  rw [hde] at hRd
  obtain ⟨hreg, hv⟩ := adjacentContinuation_eval F n _ ν D D' hi hRd s
  have he := hfe (1 - s) (by simp) (by rw [sub_sub_cancel]; exact hreg) hs
  rw [sub_sub_cancel, RatFunc.eval_C, RingHom.id_apply] at he
  exact hv.trans he

end Langlands.Shahidi
