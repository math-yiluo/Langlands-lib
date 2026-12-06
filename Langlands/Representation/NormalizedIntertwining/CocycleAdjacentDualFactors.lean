import Langlands.Representation.RankinSelberg.AdjacentRankLargeTwistLDivisibility
import Langlands.Representation.RankinSelberg.LanglandsGammaFactor
import Langlands.Representation.NormalizedIntertwining.NormalizingFactor
import Langlands.Weil.Representation.IsomorphismInvarianceProof

/-! # The dual L-polynomial of an adjacent pair -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Polynomial RankinSelberg

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n
local instance : MeasurableSpace F.Carrier := borel _

private theorem langlandsQuotient_of_equiv {n : ℕ}
    {d : PadicField.TopologicalData.TemperedLanglandsDatum.{uV, uF}
      F.canonicalTopologicalData n}
    {A A' : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (e : A.representation.Equiv A'.representation) (h : d.IsLanglandsQuotient A) :
    d.IsLanglandsQuotient A' := by
  obtain ⟨hirr, q, hq⟩ := h
  exact ⟨(Weil.IsomorphismInvariance.irreducible_iff e).mp hirr,
    e.toIntertwiningMap.comp q, e.surjective.comp hq⟩

/-- The reflected L-polynomial used by the gamma factor of `π × σ̃` is the
L-polynomial of `σ × π̃`. This uses admissibility of `σ` for smooth biduality. -/
theorem isLanglandsDualPairLPolynomial_of_reverse
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier)
    {r t : ℕ}
    {π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
    {σ : SmoothRep.{0, uF, max uF uW} ℂ (GeneralLinear (t + 1) F.Carrier)}
    (hσ : σ.IsAdmissible) {P : ℂ[X]}
    (hP : IsLanglandsPairLPolynomial.{uF, uW, uV} F ψ μ σ π.contragredient P) :
    IsLanglandsDualPairLPolynomial.{uF, uV, uW} F ψ μ π σ.contragredient P := by
  let e := SmoothRep.equivOfIso
    (SmoothRep.bidualIso (compactOpen_cofinal F F.canonicalTopologicalData (t + 1)) σ hσ)
  obtain ⟨⟨d, hd⟩, hπ, h⟩ := hP
  refine ⟨hπ, ⟨d, langlandsQuotient_of_equiv F e hd⟩, ?_⟩
  intro a b ha hb
  have hL := h b a (langlandsQuotient_of_equiv F e.symm hb) ha
  have hswap := (Padic.isPadicSymmetricLPolynomial_comm F ψ μ _ _ P).mp hL
  exact (Padic.isPadicSymmetricLPolynomial_characterChange F ψ (-1) μ _ _ P).mp hswap

/-- The gamma factor of `π × σ̃` evaluates using the L-polynomial of `σ × π̃`
at the reflected argument whenever that denominator is nonzero. -/
theorem eval_langlandsPairGammaFactor_of_reverse
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier)
    {r t : ℕ}
    {π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
    {σ : SmoothRep.{0, uF, max uF uW} ℂ (GeneralLinear (t + 1) F.Carrier)}
    (hσ : σ.IsAdmissible) {P Pd : ℂ[X]} {e : ℂˣ × ℤ} {G : RationalFunctions}
    (hP : IsLanglandsPairLPolynomial.{uF, uV, uW} F ψ μ π σ.contragredient P)
    (hPd : IsLanglandsPairLPolynomial.{uF, uW, uV} F ψ μ σ π.contragredient Pd)
    (he : IsLanglandsPairEpsilonFactor.{uF, uV, uW} F ψ μ π σ.contragredient e)
    (hG : IsLanglandsPairGammaFactor.{uF, uV, uW} F ψ μ π σ.contragredient G)
    (s : ℂ) (hne : Pd.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (1 - s)) ≠ 0) :
    Pd.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (1 - s)) *
        RatFunc.eval (RingHom.id ℂ) (spectralPoint F.canonicalTopologicalData.residueCardinality s) G =
      P.eval (spectralPoint F.canonicalTopologicalData.residueCardinality s) *
        epsilonMonomial F.canonicalTopologicalData.residueCardinality e.1 e.2 s := by
  have hdual := isLanglandsDualPairLPolynomial_of_reverse F ψ μ hσ hPd
  let G₀ := langlandsPairGammaUnit F ψ μ π σ.contragredient ⟨e, he⟩ ⟨P, hP⟩ ⟨Pd, hdual⟩
  have hG₀ : IsLanglandsPairGammaFactor.{uF, uV, uW} F ψ μ π σ.contragredient G₀ :=
    ⟨e, P, Pd, he, hP, hdual, langlandsPairGammaUnit_eq_expression F ψ μ π σ.contragredient
      ⟨e, he⟩ ⟨P, hP⟩ ⟨Pd, hdual⟩⟩
  rw [hG.unique hG₀]
  change _ * RatFunc.eval (RingHom.id ℂ)
    (spectralPoint F.canonicalTopologicalData.residueCardinality s) (G₀ : RationalFunctions) = _
  rw [langlandsPairGammaUnit_eval ⟨e, he⟩ ⟨P, hP⟩ ⟨Pd, hdual⟩ s hne]
  field_simp

/-- The Langlands pair gamma factor for two blocks of positive rank. -/
def IsBlockPairGammaFactor
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n t : ℕ}
    (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (D : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    (G : RationalFunctions) : Prop :=
  match n, t, A, D with
  | _ + 1, _ + 1, A, D => IsLanglandsPairGammaFactor.{uF, uV, uV} F ψ ν.val A D G
  | _, _, _, _ => False

/-- The L-polynomials of the two opposite pairs and the epsilon factor construct
the gamma factor. Its value satisfies the crossed polynomial identity at each
point where the reflected L-polynomial evaluation is nonzero. -/
theorem exists_blockPairGammaFactor_of_factors
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n t : ℕ}
    (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (D : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    (hD : D.IsAdmissible) {P Pd : ℂ[X]} {e : ℂˣ × ℤ}
    (hP : IsBlockPairLPolynomial.{uF, uV} F ψ ν A D.contragredient P)
    (hPd : IsBlockPairLPolynomial.{uF, uV} F ψ ν D A.contragredient Pd)
    (he : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν A D.contragredient e) :
    ∃ G, IsBlockPairGammaFactor.{uF, uV} F ψ ν A D.contragredient G ∧
      ∀ s : ℂ,
        Pd.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (1 - s)) ≠ 0 →
        Pd.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (1 - s)) *
          RatFunc.eval (RingHom.id ℂ) (spectralPoint F.canonicalTopologicalData.residueCardinality s) G =
        P.eval (spectralPoint F.canonicalTopologicalData.residueCardinality s) *
          epsilonMonomial F.canonicalTopologicalData.residueCardinality e.1 e.2 s := by
  cases n with
  | zero => exact False.elim hP
  | succ n =>
    cases t with
    | zero => exact False.elim hP
    | succ t =>
      change IsLanglandsPairLPolynomial.{uF, uV, uV} F ψ ν.val A D.contragredient P at hP
      change IsLanglandsPairLPolynomial.{uF, uV, uV} F ψ ν.val D A.contragredient Pd at hPd
      change IsLanglandsPairEpsilonFactor.{uF, uV, uV} F ψ ν.val A D.contragredient e at he
      have hdual := isLanglandsDualPairLPolynomial_of_reverse F ψ ν.val hD hPd
      let G := langlandsPairGammaUnit F ψ ν.val A D.contragredient ⟨e, he⟩
        ⟨P, hP⟩ ⟨Pd, hdual⟩
      have hG : IsLanglandsPairGammaFactor.{uF, uV, uV} F ψ ν.val A D.contragredient G :=
        ⟨e, P, Pd, he, hP, hdual, langlandsPairGammaUnit_eq_expression F ψ ν.val A
          D.contragredient ⟨e, he⟩ ⟨P, hP⟩ ⟨Pd, hdual⟩⟩
      exact ⟨G, hG, eval_langlandsPairGammaFactor_of_reverse F ψ ν.val hD hP hPd he hG⟩

end Langlands.NormalizedIntertwining
